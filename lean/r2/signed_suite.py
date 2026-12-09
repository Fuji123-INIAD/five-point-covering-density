"""Generate, check and join the finite signed-strip diameter theorems."""
import argparse
import csv
import json
import math
import os
from pathlib import Path
import subprocess
import time
from functools import lru_cache
from prime_suite import check_audit
from composite import combine, pack
from split_diameter import divide

ROOT = Path(__file__).resolve().parents[1]
FAMILY = ROOT / 'CoverFive/R2SignedFamily'
OBJECTS = ROOT / '.lake/build/lib/lean'
DIAMETERS = ROOT / 'r2/signed-diameters.txt'
NAMESPACE = 'CoverFive.Finite.R2Composite.SignedD'


def parents(nodes, op):
    if len(nodes) == 1:
        return nodes[0]
    m = len(nodes)//2
    return f'({op} {parents(nodes[:m], op)} {parents(nodes[m:], op)})'


class Search:
    def __init__(self, d):
        self.d = d
        self.mask = lru_cache(maxsize=None)(self.mask)
        self.signed = lru_cache(maxsize=None)(self.signed)

    def mask(self, x):
        d = self.d
        low, different = 0, 0
        for t in range(1, d):
            r = t*x % d
            if 11*r <= d:
                low |= 1 << t
            if r:
                different |= 1 << t
        return low, different

    def pair(self, x, y):
        valid = self.mask(x)[0] & self.mask(y)[0] & self.mask(abs(x-y))[1]
        return (valid & -valid).bit_length() - 1 if valid else 0

    def signed(self, g, k, l):
        d = self.d
        coords = (0, g, k, l)
        nonzero = self.mask(g)[1] | self.mask(k)[1] | self.mask(l)[1]
        for anchor in coords:
            slopes = nonzero
            for x in coords:
                slopes &= self.mask((x-anchor) % d)[0]
            if slopes:
                return (slopes & -slopes).bit_length() - 1
        raise ValueError(f'diameter {d} requires physical lifts at {g}, {k}, {l}')


def source(d):
    search = Search(d)
    lines = ['import CoverFive.R2SignedClasses', f'namespace {NAMESPACE}{d}', '',
             'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']
    divisors = [g for g in range(1, d) if d % g == 0]
    for g in divisors:
        first = [search.pair(g,k) if k not in (0,g) else 0 for k in range(d)]
        bad = [k for k in range(1, d) if k != g and not first[k]]
        blocks = [bad[i:i+12] for i in range(0, len(bad), 12)] or [[]]
        lines.append(f'namespace G{g}')
        for i, ks in enumerate(blocks):
            lines.append(f'private def ks{i} : List ℕ := {ks}')
        # Same binary association as the proof below.
        def concat(ns):
            if len(ns)==1:
                return ns[0]
            m=len(ns)//2
            return f'({concat(ns[:m])} ++ {concat(ns[m:])})'
        lines.append('private def bad : List ℕ := '+concat([f'ks{i}' for i in range(len(blocks))]))
        lines.extend(['private def table : Array ℕ := #[\n  '+',\n  '.join(
            pack(first[j:j+64]) for j in range(0,d,64))+']',
            'private def slope (i : ℕ) : ℕ := (table[i/64]! >>> (12*(i%64)))%4096'])
        intervals = []
        for start in range(0, d, 256):
            name = f'first{start}'
            intervals.append(name)
            lines.append(f'private theorem {name} : Holds (firstTest {d} {g} bad slope) {start} {min(d,start+256)} := holds_of_check (by decide)')
        for i, ks in enumerate(blocks):
            packed = []
            for k in ks:
                row = 0
                for j, l in enumerate(bad):
                    t = search.pair(k,l) if k != l else 0
                    if not t and k != l and math.gcd(g,k,l,d)==1:
                        t = 4096 + search.signed(g,min(k,l),max(k,l))
                    row |= t << (13*j)
                packed.append(hex(row))
            lines.append(f'private theorem block{i} : TerminalRows {d} {g} bad ks{i} :=\n  grid_sound (data:=[{",".join(packed)}]) (by decide)')
        combined = parents([f'block{i}' for i in range(len(blocks))], 'append_rows')
        lines.extend([f'theorem verified : SignedClass {d} {g} :=',
                      f'  signedClass_of_checks slope bad {combine(intervals)} {combined}', f'end G{g}', ''])
    lines.extend([f'private def ds : List ℕ := {divisors}',
                  f'private theorem allClasses : ∀ g∈ds, SignedClass {d} g := by',
                  '  intro g hg','  simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hg',
                  '  rcases hg with '+'|'.join('rfl' for _ in divisors)])
    lines.extend(f'  · exact G{g}.verified' for g in divisors)
    lines.extend([f'theorem complete {{S : Shape}} (hd : S.d={d}) (ha : 0<S.a) (hab : S.a<S.b)',
                  '    (hbc : S.b<S.c) (hcd : S.c<S.d) (hp : content S.a S.b S.c S.d=1) : PeriodicBound S.points :=',
                  '  all_of_signed_classes (signedClasses_of_divisors (ds:=ds) (by decide) allClasses) hd ha hab hbc hcd hp',
                  f'#print axioms {NAMESPACE}{d}.complete',f'end {NAMESPACE}{d}', ''])
    search.mask.cache_clear()
    search.signed.cache_clear()
    return '\n'.join(lines)


@lru_cache(maxsize=1)
def pivot_diameters():
    with (ROOT/'verification/r2-signed-host.tsv').open() as f:
        return {int(r['diameter']) for r in csv.DictReader(f,delimiter='\t') if int(r['source_bytes'])>=110000}


def active_source(d):
    if d not in pivot_diameters():
        return source(d)
    from minimum_pivot import source as pivot_source
    text, _ = pivot_source(d)
    # Only the containing namespace changes. The original coordinate
    # quantifiers and the inexpensive full-diameter public API are identical.
    return text.replace(f'R2Composite.PivotD{d}',f'R2Composite.SignedD{d}')


def lean(path, logdir, expected=None):
    obj = OBJECTS / path.relative_to(ROOT).with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    start = time.monotonic()
    log = logdir/(path.stem+'.log')
    with log.open('w') as f:
        p = subprocess.Popen(['lake','env','lean','-j1','-s','65536','--root=.','-o',str(obj),str(path)],
                             cwd=ROOT,stdout=f,stderr=subprocess.STDOUT)
        _, status, usage=os.wait4(p.pid,0)
        p.returncode=os.waitstatus_to_exitcode(status)
    result=log.read_text()
    if p.returncode:
        raise RuntimeError(f'{path}: {result[-5000:]}')
    audit=check_audit(result,expected) if expected else None
    print(json.dumps(dict(module=path.stem, seconds=round(time.monotonic()-start,2),
        rss_kib=usage.ru_maxrss, source_bytes=path.stat().st_size, olean_bytes=obj.stat().st_size,axioms=audit)),flush=True)


def balanced(ds, count):
    weights_file=ROOT/'verification/r2-signed-active.tsv'
    with weights_file.open() as f:
        weights={int(r['diameter']):int(r['source_bytes']) for r in csv.DictReader(f,delimiter='\t')}
    if set(weights)!=set(ds):
        raise ValueError('shard weights do not cover all declared diameter labels')
    batches=[[] for _ in range(count)]
    totals=[0]*count
    for d in sorted(ds,key=lambda n:(-weights[n],n)):
        i=min(range(count),key=lambda k:(totals[k],k))
        batches[i].append(d)
        totals[i]+=weights[d]
    return [sorted(batch) for batch in batches]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['shard','prepare','join','pilot','inventory'])
    parser.add_argument('--shards',type=int,default=96)
    parser.add_argument('--shard',type=int,default=0)
    parser.add_argument('--logs',type=Path,default=Path('/tmp/r2-signed'))
    parser.add_argument('--diameters',type=int,nargs='*')
    args=parser.parse_args()
    ds=[int(x) for x in DIAMETERS.read_text().splitlines()]
    if ds!=sorted(set(ds)) or not 0<=args.shard<args.shards:
        raise ValueError('invalid batch metadata')
    FAMILY.mkdir(exist_ok=True)
    args.logs.mkdir(parents=True,exist_ok=True)
    if args.mode=='inventory':
        for d in balanced(ds,args.shards)[args.shard]:
            print(d)
        return
    if args.mode=='join':
        for d in ds:
            if not (OBJECTS/f'CoverFive/R2SignedFamily/D{d}.olean').exists():
                raise ValueError(f'missing diameter {d}')
        path=ROOT/'CoverFive/R2SignedBand.lean'
        lean(path,args.logs,'CoverFive.R2SignedBand.signed_periodic')
    else:
        jobs=args.diameters or (balanced(ds,args.shards)[args.shard] if args.mode=='shard' else ds)
        for d in jobs:
            path=FAMILY/f'D{d}.lean'
            raw=active_source(d)
            path.write_text(raw)
            leaves=divide(path,path,limit=45000) if len(raw.encode())>110000 else [path]
            if args.mode!='prepare':
                logdir=args.logs/f'D{d}'
                logdir.mkdir(parents=True,exist_ok=True)
                for leaf in leaves:
                    lean(leaf, logdir, NAMESPACE+str(d)+'.complete' if leaf==path else None)
                print(f'COMPLETE diameter={d} modules={len(leaves)}',flush=True)


if __name__=='__main__':
    main()
