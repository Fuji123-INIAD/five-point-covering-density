#!/usr/bin/env python3
"""Replay the complete primitive mixed-diameter grid in bounded rectangular tiles."""
import argparse
import gzip
import hashlib
import json
import math
import subprocess
from pathlib import Path
from composite_mixed import Search, numeric, intervals, cases
from composite import combine
from prime_suite import check_audit
from split_diameter import divide
from seed_grid import transform as seeded_source

ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'CoverFive/R2Grid'
OBJS=ROOT/'.lake/build/lib/lean/CoverFive/R2Grid'
DSFILE=ROOT/'r2/composite-mixed-diameters.txt'
CORE='CoverFive.Finite.R2Composite'


def join(f,names):return combine(names).replace('holds_join',f)


def render(d,archive):
    s=Search(d,archive,True); ns=f'{CORE}.GridD{d}'
    lines=['import CoverFive.R2MixedGrid','',f'namespace {ns}',
           'set_option maxRecDepth 100000','set_option maxHeartbeats 0','']
    numeric(lines,'forward',s.forward);numeric(lines,'undo',s.undo)
    mu='fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid '+str(d)+' a)'
    moves=intervals(lines,'moves',mu,d)
    lines.append(f'private theorem validMoves : Holds ({mu}) 0 {d} := {moves}')
    nodes=0
    for g in sorted(s.groups):
        first=[0 if k in (0,g) else s.slope(g,k) for k in range(d)]
        bad=[k for k in range(1,d) if k!=g and not first[k]]
        lines.extend([f'namespace G{g}',f'private def bad : List ℕ := {bad}'])
        numeric(lines,'slope',first)
        fh=intervals(lines,'first',f'firstTest {d} {g} bad slope',d)
        # A typical tile contains 64 numeric checks. A failed physical cell
        # alone can entail d/g+1 candidate checks; use smaller row tiles for
        # low-denominator orbits. Short-lived closed proof terms are opaque.
        ncols=8; nrows=4 if d//g>250 else 8
        xc=[bad[i:i+nrows] for i in range(0,len(bad),nrows)]
        yc=[bad[i:i+ncols] for i in range(0,len(bad),ncols)]
        for i,xs in enumerate(xc):lines.append(f'private def x{i} : List ℕ := {xs}')
        for j,ys in enumerate(yc):lines.append(f'private def y{j} : List ℕ := {ys}')
        full=[]
        for i,xs in enumerate(xc):
            row=[]
            for j,ys in enumerate(yc):
                tile=[]
                for k in xs:
                    tags=0; physical=[]
                    for m,l in enumerate(ys):
                        t=s.slope(k,l) if k!=l else 0
                        if not t and k!=l and math.gcd(g,k,l)==1:
                            h=s.signed_slope(g,k,l)
                            if h:
                                t=4096+h;s.stats['signed_pairs']+=1
                            else:
                                t=8192; physical.append(s.fiber(g,k,l,0,d//g+1));s.stats['physical_pairs']+=1
                        tags|=t<<(14*m)
                    tile.append('⟨'+hex(tags)+',['+','.join(physical)+']⟩')
                name=f'tile{i}_{j}';row.append(name);nodes+=1
                lines.extend([f'private theorem {name} : Grid undo {d} {g} x{i} y{j} :=',
                    '  grid_of_check (rs:=['+','.join(tile)+']) validMoves (by decide)'])
            name=f'row{i}';full.append(name)
            lines.append(f'private theorem {name} : Grid undo {d} {g} x{i} bad := '+join('grid_join_cols',row))
        grid=join('grid_join_rows',full) if full else '(by intro k hk; simp [bad] at hk)'
        lines.extend([f'theorem verified : MixedClass undo {d} {g} :=',f'  mixedClass_of_checks slope bad {fh} {grid}',f'end G{g}',''])
    ds=sorted(s.groups)
    lines.extend([f'private def ds : List ℕ := {ds}',f'private theorem verified : ∀ g∈ds, MixedClass undo {d} g := by'])
    cases(lines,'g','ds,',ds,[f'G{g}.verified' for g in ds],2)
    lines.extend([f'theorem primitive_diameter {{S : Shape}} (hd : S.d={d}) (ha : 0<S.a) (hab : S.a<S.b)',
        '    (hbc : S.b<S.c) (hcd : S.c<S.d) (hp : content S.a S.b S.c S.d=1) (gap : S.a≤S.d-S.c) :',
        '    PeriodicBound S.points :=',
        '  all_of_mixed_classes forward undo validMoves (mixed_classes_of_divisors (ds:=ds) (by decide) verified) hd ha hab hbc hcd hp gap',
        f'#print axioms {ns}.primitive_diameter',f'end {ns}',''])
    s.masks.cache_clear();return '\n'.join(lines),dict(s.stats,tiles=nodes)


def membership(ds):
    header=''.join(f'import CoverFive.R2Grid.D{d}\n' for d in ds)+'import CoverFive.R2Domain\n\nnamespace CoverFive.R2GridBand\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    entries=',\n'.join(f'  ⟨{d}, fun S => @Finite.R2Composite.GridD{d}.primitive_diameter S⟩' for d in ds)
    return header+'private def entries : List R2Domain.Entry := [\n'+entries+']\n'+"""def diameters : List ℕ := entries.map R2Domain.Entry.d

theorem grid_periodic {d : ℕ} (h : d∈diameters) : R2Domain.Bound d := R2Domain.fromEntries entries h
#print axioms CoverFive.R2GridBand.grid_periodic
end CoverFive.R2GridBand
"""


def compile_file(target,obj,name,logs):
    logs.mkdir(exist_ok=True,parents=True);obj.parent.mkdir(exist_ok=True,parents=True)
    metrics=logs/f'{target.stem}.time'; log=logs/f'{target.stem}.log'
    with log.open('w') as f:
        proc=subprocess.run(['/usr/bin/time','-f','%e %M','-o',str(metrics),
          'lake','env','lean','-j1','--root=.','-o',str(obj),str(target)],cwd=ROOT,stdout=f,stderr=subprocess.STDOUT)
    output=log.read_text()
    if name or proc.returncode: print(output[-2200:],flush=True)
    proc.check_returncode()
    elapsed,rss=metrics.read_text().split()
    return dict(wall_s=float(elapsed),rss_kib=int(rss),source_bytes=target.stat().st_size,
       olean_bytes=obj.stat().st_size,sha256=hashlib.sha256(target.read_bytes()).hexdigest(),
       axioms=check_audit(output,name) if name else None)


def assigned(ds, count, i):
    path=ROOT/'r2/seed-grid-work.tsv'
    costs={}
    for row in path.read_text().splitlines()[1:]:
        d,tiles,physical,archive,_,anchors=map(int,row.split())
        # The anchors enumerate precisely the smaller coordinates on which the
        # physical restoration predicate runs. This is a scheduling estimate;
        # all periodic-cover obligations remain in each Lean root.
        costs[d]=32*tiles + anchors + 3*physical + 3*archive
    if sorted(costs)!=ds: raise ValueError('work estimates disagree with diameter inventory')
    groups=[[] for _ in range(count)]
    load=[0]*count
    for d in sorted(ds,key=lambda n:(-costs[n],n)):
        worker=min(range(count),key=lambda n:(load[n],n))
        groups[worker].append(d);load[worker]+=costs[d]
    return groups[i]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['prepare','shard','join','generate']);p.add_argument('--shard',type=int,default=0)
    p.add_argument('--shards',type=int,default=96);p.add_argument('--diameters',type=int,nargs='+');p.add_argument('--archive',type=Path)
    p.add_argument('--logs',type=Path,default=Path('/tmp/r2-grid-logs'));p.add_argument('--sources',type=Path,default=SRC)
    p.add_argument('--split-threshold',type=int,default=120000,help='split generated sources larger than this UTF-8 byte count')
    a=p.parse_args(); ds=list(map(int,DSFILE.read_text().split()));a.logs.mkdir(exist_ok=True,parents=True)
    if len(ds)!=645 or ds!=sorted(set(ds)):p.error('unexpected diameter inventory')
    dispatcher=ROOT/'CoverFive/R2GridBand.lean'
    if a.mode in ('prepare','join'):
        dispatcher.write_text(membership(ds))
        if a.mode=='join':
            if any(not (OBJS/f'D{d}.olean').is_file() for d in ds):p.error('missing compiled leaf')
            print(compile_file(dispatcher,OBJS.parent/'R2GridBand.olean','CoverFive.R2GridBand.grid_periodic',a.logs))
        return
    if a.archive is None: p.error('--archive is required')
    if not 0<=a.shard<a.shards:p.error('invalid shard')
    select=a.diameters or assigned(ds,a.shards,a.shard)
    a.sources.mkdir(exist_ok=True,parents=True)
    for d in select:
        code,stats=render(d,a.archive)
        code=seeded_source(d,code)
        target=a.sources/f'D{d}.lean';target.write_text(code)
        if a.mode=='shard':
            packed=code.encode()
            (a.logs/f'D{d}.lean.gz').write_bytes(gzip.compress(packed,compresslevel=6,mtime=0))
            parts=divide(target,target,48000,root=ROOT) if len(packed)>a.split_threshold else [target]
            outputs=[]
            for part in parts:
                dep=part.relative_to(ROOT).with_suffix('.olean')
                obj=ROOT/'.lake/build/lib/lean'/dep
                audit=f'{CORE}.GridD{d}.primitive_diameter' if part==target else None
                work=compile_file(part,obj,audit,a.logs/f'parts{d}')
                work['module']='.'.join(dep.with_suffix('').parts)
                outputs.append(work)
            (a.logs/f'grid-parts-{d}.json').write_text(json.dumps(outputs,indent=2)+'\n')
            stats.update(wall_s=round(sum(x['wall_s'] for x in outputs),3),rss_kib=max(x['rss_kib'] for x in outputs),
                source_bytes=len(packed),split_source_bytes=sum(x['source_bytes'] for x in outputs),
                olean_bytes=sum(x['olean_bytes'] for x in outputs),modules=len(outputs),
                sha256=hashlib.sha256(packed).hexdigest(),axioms=outputs[-1]['axioms'])
        print('GRID',d,json.dumps(stats),flush=True)
        (a.logs/f'grid-{d}.json').write_text(json.dumps(stats,indent=2)+'\n')

if __name__=='__main__':main()
