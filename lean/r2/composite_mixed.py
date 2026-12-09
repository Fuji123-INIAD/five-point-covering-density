#!/usr/bin/env python3
"""Generate a complete primitive weak-reflection proof, including physical misses.

The six-column archive is used only for exact (a,b,c,d) positive records, with
matches on all four coordinates. The proposed modular slopes, transports,
coverage of exception lists, and the physical mask checks generate Lean proofs.
"""
import argparse
import math
from functools import lru_cache
from pathlib import Path
from composite import pack, combine


def archive_for_d(path, d):
    # Seek only to boundaries between complete lines in the sorted stream.
    # This lookup affects witness discovery alone; Lean checks all components.
    with path.open('rb') as f:
        f.seek(0,2)
        lo, hi = 0, f.tell()
        while hi-lo > 65536:
            mid = (lo+hi)//2
            f.seek(mid)
            f.readline()
            addr = f.tell()
            line = f.readline()
            if not line or int(line.split(maxsplit=1)[0]) >= d:
                hi = addr
            else:
                lo = f.tell()
        f.seek(lo)
        result = {}
        for line in f:
            D, a, b, c, q, m = map(int,line.split())
            if D > d:
                break
            if D==d:
                result[a,b,c] = q,m
        return result


class Search:
    def __init__(self,d,archive,signed):
        self.d, self.signed = d,signed
        self.archive = archive_for_d(archive,d)
        self.used = set()
        self.stats = dict(signed_pairs=0, physical_pairs=0, physical_inputs=0, archive_uses=0)
        units = [v for v in range(1,d) if math.gcd(v,d)==1]
        self.forward, self.undo = [0]*d, [0]*d
        self.groups = {}
        for a in range(1,d):
            g=math.gcd(a,d)
            # v*g=a mod d; the unique v chosen for a is reused throughout.
            if g not in self.groups:
                self.groups[g] = {}
                for v in units:
                    self.groups[g].setdefault(v*g%d,v)
            v=self.groups[g][a]
            self.undo[a]=v
            self.forward[a]=pow(v,-1,d)

    @lru_cache(maxsize=None)
    def masks(self,x):
        low=nz=0
        for t in range(1,self.d):
            r=t*x%self.d
            if 11*r<=self.d: low |= 1<<t
            if r: nz |= 1<<t
        return low,nz

    def slope(self,x,y):
        n=self.masks(x)[0]&self.masks(y)[0]&self.masks(abs(x-y))[1]
        return (n&-n).bit_length()-1 if n else 0

    def signed_slope(self,g,k,l):
        d=self.d
        coords=(0,g,k,l)
        nonzero=self.masks(g)[1] | self.masks(k)[1] | self.masks(l)[1]
        # For width < d/2 an interval containing 0 has exactly the centered
        # residues in that interval. Try each of the four left endpoints.
        for anchor in coords:
            mask=nonzero
            for x in coords:
                mask &= self.masks((x-anchor)%d)[0]
            if mask:
                t=(mask & -mask).bit_length()-1
                values=[t*x%d for x in coords]
                centered=[v if 2*v<=d else v-d for v in values]
                if not any(centered) or 11*(max(centered)-min(centered))>d:
                    raise ValueError('invalid circular arc witness')
                return t
        return 0

    def physical_record(self,a,b,c):
        d=self.d
        # If an archived record applies, re-use it directly. All other points
        # need just one of the two remaining four-point slope witnesses.
        record=self.archive.get((a,b,c))
        if record is not None:
            q,m=record
            if not 0<q<128 or not 0<m<2**64: raise ValueError('archive record too wide')
            self.used.add((a,b,c)); self.stats['archive_uses']+=1
            return 8192+(q<<14)+(m<<21),85
        for h,x,y,tag in ((c,a,b,0),(d-a,b-a,c-a,4096)):
            for t in range(1,h):
                r,s=t*x%h,t*y%h
                if r!=s and 11*max(r,s)<=h: return tag+t,14
        raise ValueError(f'd={d},a={a},b={b},c={c}: slopes and archived witness missing')

    def fiber(self,g,k,l,lo,hi):
        bits=offset=0
        for j in range(lo,hi):
            a=g*j
            if not 0<a<self.d or math.gcd(a,self.d)!=g:continue
            v=self.undo[a]; b=v*k%self.d; c=v*l%self.d
            if not a<b<c or a>self.d-c or math.gcd(a,b,c,self.d)!=1:continue
            word,width=self.physical_record(a,b,c)
            bits+=word<<offset; offset+=width
            self.stats['physical_inputs']+=1
        return hex(bits)


def numeric(lines,name,values):
    lines.extend([f'private def {name}Data : Array ℕ := #[\n  '+',\n  '.join(
        pack(values[i:i+64]) for i in range(0,len(values),64))+']',
        f'private def {name} (i : ℕ) : ℕ := ({name}Data[i/64]! >>> (12*(i%64)))%4096',''])


def intervals(lines,prefix,test,d):
    names=[]
    for lo in range(0,d,128):
        n=f'{prefix}{lo}';names.append(n)
        lines.extend([f'private theorem {n} : Holds ({test}) {lo} {min(d,lo+128)} :=',
                      '  holds_of_check (by decide)'])
    return combine(names)


def cases(lines,var,relation,raw,branches,indent):
    lines.append(' '*indent+f'intro {var} h')
    if not raw:
        lines.append(' '*indent+'simp at h');return
    lines.append(' '*indent+f'simp only [{relation}List.mem_cons,List.not_mem_nil,or_false] at h')
    lines.append(' '*indent+'rcases h with '+'|'.join('rfl' for _ in raw))
    for b in branches:lines.append(' '*indent+'· exact '+b)


def render(d,archive,signed=False):
    s=Search(d,archive,signed); ns=f'CoverFive.Finite.R2Composite.MixedD{d}'
    lines=['import CoverFive.'+('R2Signed' if signed else 'R2CompositeMixed'),'',f'namespace {ns}',
           'set_option maxRecDepth 100000','set_option maxHeartbeats 0','']
    numeric(lines,'forward',s.forward);numeric(lines,'undo',s.undo)
    mu='fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid '+str(d)+' a)'
    moves=intervals(lines,'moves',mu,d)
    lines.extend([f'private theorem validMoves : Holds ({mu}) 0 {d} := {moves}',''])
    for g in sorted(s.groups):
        first=[0 if k in (0,g) else s.slope(g,k) for k in range(d)]
        bad=[k for k in range(1,d) if k!=g and not first[k]]
        lines.extend([f'namespace G{g}',f'private def bad : List ℕ := {bad}'])
        numeric(lines,'slope',first)
        firstProof=intervals(lines,'first',f'firstTest {d} {g} bad slope',d)
        for i,k in enumerate(bad):
            raw=[];values=[]
            for l in bad:
                t=0 if l==k else s.slope(k,l);values.append(t)
                if t or k==l or math.gcd(g,k,l,d)!=1: continue
                raw.append(l)
                name=f'physical{k}_{l}'
                signed_t=s.signed_slope(g,k,l) if signed else 0
                if signed_t:
                    s.stats['signed_pairs']+=1
                    lines.extend([f'private theorem {name} : Physical undo {d} {g} {k} {l} :=',
                        f'  signedToPhysical forward undo validMoves (by decide) (by decide) (t:={signed_t}) (by decide)'])
                    continue
                s.stats['physical_pairs']+=1
                spans=[]
                for lo in range(0,d//g+1,128):
                    hi=min(d//g+1,lo+128);payload=s.fiber(g,k,l,lo,hi)
                    part=f'{name}_{lo}';spans.append(part)
                    lines.extend([f'private theorem {part} : LiftSpan undo {d} {g} {k} {l} {lo} {hi} :=',
                                  f'  liftSpan_of_records (data:={payload}) (by decide)'])
                lines.append(f'private theorem {name} : Physical undo {d} {g} {k} {l} := '+combine(spans).replace('holds_join','liftSpan_join'))
            lines.extend([f'private theorem row{i} : ∀ l∈bad, MixedPair undo {d} {g} {k} l := by',
                f'  apply mixedRow_sound (raw:={raw}) (data:={pack(values)}) (by decide)'])
            cases(lines,'l','',raw,[f'physical{k}_{l}' for l in raw],2)
        lines.extend([f'private def tail{len(bad)} : List ℕ := []',f'private theorem pairs{len(bad)} : MixedRows undo {d} {g} bad tail{len(bad)} := mixedRows_nil _ _ _ _'])
        for i in reversed(range(len(bad))):
            lines.extend([f'private def tail{i} : List ℕ := {bad[i]} :: tail{i+1}',f'private theorem pairs{i} : MixedRows undo {d} {g} bad tail{i} := mixedRows_cons row{i} pairs{i+1}'])
        lines.extend([f'theorem verified : MixedClass undo {d} {g} :=',f'  mixedClass_of_checks slope bad {firstProof} pairs0',f'end G{g}',''])
    ds=sorted(s.groups)
    lines.extend([f'private def ds : List ℕ := {ds}',f'private theorem verified : ∀ g∈ds, MixedClass undo {d} g := by'])
    cases(lines,'g','ds,',ds,[f'G{g}.verified' for g in ds],2)
    lines.extend([f'theorem primitive_diameter {{S : Shape}} (hd : S.d={d}) (ha : 0<S.a) (hab : S.a<S.b)',
        '    (hbc : S.b<S.c) (hcd : S.c<S.d) (hp : content S.a S.b S.c S.d=1) (gap : S.a≤S.d-S.c) :',
        '    PeriodicBound S.points :=',
        '  all_of_mixed_classes forward undo validMoves (mixed_classes_of_divisors (ds:=ds) (by decide) verified) hd ha hab hbc hcd hp gap',
        f'#print axioms {ns}.primitive_diameter',f'end {ns}',''])
    s.stats['distinct_archived_shapes']=len(s.used)
    s.masks.cache_clear()
    return '\n'.join(lines),s.stats


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('diameters',type=int,nargs='+');parser.add_argument('--archive',type=Path,required=True)
    parser.add_argument('--out-dir',type=Path,required=True);parser.add_argument('--signed',action='store_true')
    args=parser.parse_args();args.out_dir.mkdir(exist_ok=True,parents=True)
    if not all(4<=d<=2661 for d in args.diameters):parser.error('supported diameter range is 4..2661')
    for d in sorted(set(args.diameters)):
        source,stats=render(d,args.archive,args.signed)
        path=args.out_dir/f'R2CompositeMixedD{d}.lean';path.write_text(source)
        print(f'd={d} source_bytes={len(source.encode())} {stats}',flush=True)


if __name__=='__main__':main()
