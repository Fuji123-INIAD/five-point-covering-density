"""Recheck stored Lean declarations with the pinned 4.19.0 upstream checker.

Use prepare, then segment (all project objects, or an explicitly partial --only
sample) and/or fresh (every transitive declaration in one new environment).
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from prime_suite import check_audit

ROOT = Path(__file__).resolve().parents[1]
LOCAL = ROOT/'.lake/build/lib/lean'
PIN = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
REPO = 'https://github.com/leanprover/lean4checker.git'
MODULE = re.compile(r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*\Z',re.ASCII)
WRAPPER = 'T20R2IndependentFreshImport'

def command(args, cwd=ROOT, env=None, **kw):
    return subprocess.run(args,cwd=cwd,env=env,check=True,text=True,**kw)

def read(args,cwd=ROOT,env=None):
    return command(args,cwd,env,capture_output=True).stdout.strip()

def clean_env():
    env=os.environ.copy()
    for key in ('LEAN_PATH','LEAN_SRC_PATH','T20_REVIEW_MODULES'):
        env.pop(key,None)
    return env

def prepare(path):
    if not path.exists():
        path.parent.mkdir(exist_ok=True,parents=True)
        command(['git','init','-q',str(path)])
        command(['git','remote','add','origin',REPO],path)
        command(['git','fetch','--depth=1','origin',PIN],path)
        command(['git','checkout','-q','--detach','FETCH_HEAD'],path)
    verify_checkout(path)
    command(['lake','build','lean4checker'],path,env=clean_env())

def verify_checkout(path):
    if read(['git','rev-parse','HEAD'],path)!=PIN:
        raise ValueError('checker is not the pinned commit')
    command(['git','diff','--quiet',PIN,'--'],path)
    pinned=(path/'lean-toolchain').read_text().strip()
    if pinned!='leanprover/lean4:v4.19.0' or pinned!=(ROOT/'lean-toolchain').read_text().strip():
        raise ValueError('checker and project must both use the fixed 4.19.0 toolchain')

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def monitored(argv,env,log):
    start=time.monotonic()
    with log.open('w') as out:
        proc=subprocess.Popen(argv,cwd=ROOT,env=env,stdout=out,stderr=subprocess.STDOUT,text=True)
        _,status,use=os.wait4(proc.pid,0)
        proc.returncode=os.waitstatus_to_exitcode(status)
    if proc.returncode:
        raise RuntimeError(f'kernel replay exited {proc.returncode} in {log}:\n'+log.read_text()[-6000:])
    return {'seconds':round(time.monotonic()-start,3),'user_s':round(use.ru_utime,3),
            'sys_s':round(use.ru_stime,3),'peak_rss_kib':use.ru_maxrss}

def replay(args):
    checker=args.checker.resolve()
    verify_checkout(checker)
    upstream=checker/'.lake/build/bin/lean4checker'
    if not upstream.is_file():
        raise ValueError('first build the checker with the prepare command')
    env=clean_env()
    env['LEAN_NUM_THREADS']='1'
    # Use absolute paths: Lake may report paths relative to the T20 worktree.
    original=read(['lake','env','printenv','LEAN_PATH'],env=env).split(os.pathsep)
    original=[str((ROOT/p).resolve()) for p in original if p]
    env['LEAN_PATH']=os.pathsep.join(original)
    lean=read(['lake','env','which','lean'],env=clean_env())
    if not MODULE.fullmatch(args.root):
        raise ValueError('invalid root module')
    if not (LOCAL/Path(*args.root.split('.'))).with_suffix('.olean').is_file():
        raise ValueError(f'{args.root} has no compiled object in the local project tree')
    args.out.mkdir(parents=True,exist_ok=True)
    if args.mode=='segment':
        modules={'.'.join(p.relative_to(LOCAL).with_suffix('').parts):p for p in LOCAL.rglob('*.olean')}
        names=sorted(modules)
        if args.only:
            if len(set(args.only))!=len(args.only) or set(args.only)-modules.keys():
                raise ValueError('unknown or duplicate review sample')
            names=sorted(args.only)
        if not 0<=args.shard<args.shards<=len(names):
            raise ValueError('invalid shard')
        selected=names[args.shard::args.shards]
        rows=[(n,str(modules[n].stat().st_size),digest(modules[n])) for n in names]
        manifest=''.join('\t'.join(row)+'\n' for row in rows)
        fingerprint=hashlib.sha256(manifest.encode()).hexdigest()
        (args.out/f'inputs-{args.shard}.tsv').write_text(manifest)
        checkerpath=checker/'.lake/build/lib/lean'
        env['LEAN_PATH']=os.pathsep.join([str(checkerpath),*original])
        print('REVIEW_SET',len(names),fingerprint,flush=True)
        records=[]
        for i in range(0,len(selected),args.batch):
            batch=selected[i:i+args.batch]
            with tempfile.TemporaryDirectory(prefix='t20-review-list-') as directory:
                file=Path(directory)/'modules';file.write_text('\n'.join(batch)+'\n')
                env['T20_REVIEW_MODULES']=str(file)
                log=args.out/f'segment-{args.shard}-{i}.log'
                costs=monitored([lean,'-j1','-s','65536',str(ROOT/'r2/ReviewExact.lean')],env,log)
                actual=re.findall(r'^R2_REPLAYED (\S+)$',log.read_text(),re.M)
                if actual!=batch:
                    raise ValueError(f'incomplete kernel replay in {log}')
                records.append({'modules':batch,**costs})
                print('REPLAYED',json.dumps(records[-1]),flush=True)
        summary={'mode':'sample' if args.only else 'project','checker':PIN,'root':args.root,
                 'shards':args.shards,'shard':args.shard,'manifest_sha256':fingerprint,'records':records}
        (args.out/f'segment-{args.shard}.json').write_text(json.dumps(summary,indent=2)+'\n')
    else:
        if args.only or args.shards!=1 or args.shard!=0:
            raise ValueError('fresh replay uses the complete root')
        with tempfile.TemporaryDirectory(prefix='t20-review-fresh-') as dirname:
            folder=Path(dirname)
            src=folder/f'{WRAPPER}.lean';src.write_text(f'import {args.root}\n')
            command([lean,'-j1',f'--root={folder}','-o',str(src.with_suffix('.olean')),str(src)],env=env)
            runenv={**env,'LEAN_PATH':os.pathsep.join([str(folder),*original])}
            log=args.out/'fresh.log'
            costs=monitored([str(upstream),'--fresh','-v',WRAPPER],runenv,log)
            if f'replaying {WRAPPER} with --fresh' not in log.read_text():
                raise ValueError('upstream checker did not acknowledge the fresh root')
            summary={'mode':'fresh','root':args.root,'checker':PIN,**costs}
            (args.out/'fresh.json').write_text(json.dumps(summary,indent=2)+'\n')
            print('FRESH',json.dumps(summary),flush=True)
    if args.theorem:
        if not MODULE.fullmatch(args.theorem):
            raise ValueError('invalid theorem name')
        with tempfile.TemporaryDirectory(prefix='t20-review-type-') as dirname:
            proof=Path(dirname)/'Audit.lean'
            proof.write_text(f'import {args.root}\nimport Lean.Util.ForEachExpr\n#check {args.theorem}\n#print axioms {args.theorem}\n'+
                (f'example : CoverFive.FivePointMaximum := {args.theorem}\n' if args.maximum else '')+
                'open Lean Elab Command in\nrun_cmd\n  let env ← getEnv\n'+
                f'  let some (.thmInfo t) := env.find? `{args.theorem} | throwError "expected theorem"\n'+
                '  let n ← IO.mkRef (0 : Nat)\n  t.value.forEach fun _ => n.modify (·+1)\n'+
                '  logInfo m!"REVIEW_PROOF unique_nodes={← n.get} tree_nodes={t.value.sizeWithoutSharing}"\n')
            log=read([lean,'-j1',str(proof)],env={**env,'LEAN_PATH':os.pathsep.join(original)})
            check_audit(log,args.theorem)
            (args.out/f'audit-{args.shard}.log').write_text(log+'\n')
            print(log)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['prepare','segment','fresh'])
    parser.add_argument('--checker',type=Path,required=True)
    parser.add_argument('--root')
    parser.add_argument('--theorem')
    parser.add_argument('--maximum',action='store_true',help='also require the exact unconditional target type')
    parser.add_argument('--only',nargs='+',help='check an explicitly partial sample of compiled modules')
    parser.add_argument('--shards',type=int,default=1)
    parser.add_argument('--shard',type=int,default=0)
    parser.add_argument('--batch',type=int,default=1,help='modules per sequential Lean process')
    parser.add_argument('--out',type=Path,default=Path('/tmp/t20-review'))
    args=parser.parse_args()
    if args.mode=='prepare':
        prepare(args.checker.resolve())
    else:
        if not args.root or args.batch<1 or (args.maximum and not args.theorem):
            parser.error('replay needs --root; --maximum requires --theorem; batch must be positive')
        replay(args)

if __name__=='__main__':
    main()
