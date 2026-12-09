#!/usr/bin/env python3
"""Replace physical-coordinate scans by certified per-divisor anchor lists.

The original compact-grid payloads and their ordering are kept verbatim. The
numeric kernel predicate checks the same physical cover records on a sparse
list whose exhaustiveness is independently verified from the modulus.
"""
import argparse
import math
import re
from pathlib import Path


def seed_def(d,g):
    units=[u for u in range(1,d) if math.gcd(u,d)==1]
    inverse={}
    for u in units: inverse.setdefault(u*g%d,u)
    seeds=[(a,inverse[a]) for a in range(1,(d+1)//2) if math.gcd(a,d)==g]
    return f'private def seeds : List (ℕ × ℕ) := {seeds}\nprivate def seeds_ok : seeds=anchorSeeds undo {d} {g} := by decide\n'


def replace_checks(text):
    old='grid_of_check (rs:=';new='seedGrid_of_check (rs:='
    lines=[]
    for line in text.splitlines():
        if old in line:
            if 'validMoves (by decide)' not in line:raise ValueError('unexpected grid certificate form')
            line=line.replace(old,new).replace('validMoves (by decide)','validMoves seeds_ok (by decide)')
        lines.append(line)
    return '\n'.join(lines)+'\n'


def transform(d,text):
    text=text.replace('import CoverFive.R2MixedGrid\n','import CoverFive.R2SeedGrid\n')
    if 'import CoverFive.R2SeedGrid\n' not in text:raise ValueError('expected the original unsplit grid')
    def section(m):
        g=int(m[1]);body=m[2]
        # No physical tag exists in this whole class; its point list is never
        # read by reduction, and definitional equality needs no finite replay.
        if re.search(r'⟨0x[0-9a-f]+,\[0x',body):
            data=seed_def(d,g)
        else:
            data=(f'private def seeds := anchorSeeds undo {d} {g}\n'
                  f'private def seeds_ok : seeds=anchorSeeds undo {d} {g} := rfl\n')
        return f'namespace G{g}\n'+data+body+f'end G{g}'
    text=re.sub(r'^namespace G(\d+)\n(.*?)^end G\1$',section,text,flags=re.M|re.S)
    return replace_checks(text)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();text=a.source.read_text();m=re.search(r'^namespace CoverFive.Finite.R2Composite.GridD(\d+)$',text,re.M)
    if not m:raise ValueError('missing diameter namespace')
    a.output.parent.mkdir(exist_ok=True,parents=True);a.output.write_text(transform(int(m[1]),text))

if __name__=='__main__':main()
