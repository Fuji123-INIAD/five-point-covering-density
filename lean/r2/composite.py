#!/usr/bin/env python3
"""Generate kernel proofs for diameters with no primitive three-pair failures.

Twelve-bit candidate slopes are untrusted. Every first-column label belongs
in a checked interval, and each ordered pair from the two exception lists
is checked by Lean. The mathematical reduction is R2Composite.all_of_classes.
"""
import argparse
import math
from pathlib import Path


def pack(values):
    if any(t < 0 or t >= 4096 for t in values):
        raise ValueError('a slope does not fit in twelve bits')
    return hex(sum(t << (12 * i) for i, t in enumerate(values)))


def tables(d):
    # A Python integer is an untrusted incidence bit-mask over candidate slopes.
    low, different = {}, {}
    def masks(x):
        if x not in low:
            lm = dm = 0
            for t in range(1, d):
                r = (x*t) % d
                if 11*r <= d:
                    lm |= 1 << t
                if r:
                    dm |= 1 << t
            low[x], different[x] = lm, dm
    def slope(x, y):
        for n in (x, y, abs(x-y)):
            masks(n)
        eligible = low[x] & low[y] & different[abs(x-y)]
        return (eligible & -eligible).bit_length()-1 if eligible else 0

    out = {}
    for g in range(1, d):
        if d % g:
            continue
        first = [0 if k in (0, g) else slope(g, k) for k in range(d)]
        bad = [k for k in range(1, d) if k != g and not first[k]]
        rows = []
        for k in bad:
            row = []
            for l in bad:
                t = 0 if k == l else slope(k, l)
                if not t and k != l and math.gcd(g, k, l, d) == 1:
                    raise ValueError(f'd={d}: primitive modular miss in class {g} at ({k},{l})')
                row.append(t)
            rows.append(row)
        out[g] = (first, bad, rows)
    return out


def combine(names):
    if len(names) == 1:
        return names[0]
    mid = len(names)//2
    return f'(holds_join {combine(names[:mid])} {combine(names[mid:])})'


def render(d):
    data = tables(d)
    ns = f'CoverFive.Finite.R2Composite.D{d}'
    lines = ['import CoverFive.R2Composite', '', f'namespace {ns}', '',
             'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']
    for g, (first, bad, rows) in data.items():
        lines.extend([f'namespace G{g}', '', f'private def bad : List ℕ := {bad}',
            'private def lanes : Array ℕ := #[\n  ' + ',\n  '.join(
                pack(first[i:i+64]) for i in range(0, d, 64)) + ']',
            'private def slope (i : ℕ) : ℕ := (lanes[i/64]! >>> (12*(i%64)))%4096', ''])
        names = []
        for lo in range(0, d, 128):
            name = f'first{lo}'
            names.append(name)
            lines.extend([f'private theorem {name} : Holds (firstTest {d} {g} bad slope) {lo} {min(d,lo+128)} :=',
                          '  holds_of_check (by decide)', ''])
        for i, (k, row) in enumerate(zip(bad, rows, strict=True)):
            lines.extend([f'private theorem row{i} : checkPairs {d} {g} {k} bad {pack(row)} = true := by decide'])
        # Incrementally turn a fixed row and its verified tail into a longer
        # verified suffix. These definitions are transparent but proofs opaque.
        lines.extend(['', f'private def tail{len(rows)} : List ℕ := []',
            f'private theorem pairs{len(rows)} : PairRows {d} {g} bad tail{len(rows)} := pairRows_nil _ _ _'])
        for i in reversed(range(len(rows))):
            lines.extend([f'private def tail{i} : List ℕ := {bad[i]} :: tail{i+1}',
                f'private theorem pairs{i} : PairRows {d} {g} bad tail{i} := pairRows_cons row{i} pairs{i+1}'])
        lines.extend(['', f'theorem verified : ClassCovered {d} {g} :=',
            f'  class_of_checks slope bad {combine(names)} pairs0', '', f'end G{g}', ''])
    divisors = list(data)
    lines.extend([f'private def ds : List ℕ := {divisors}', '',
        f'private theorem verified : ∀ g∈ds, ClassCovered {d} g := by', '  intro g hg',
        '  simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hg',
        '  rcases hg with ' + '|'.join('rfl' for g in data)])
    for g in data:
        lines.append(f'  · exact G{g}.verified')
    lines.extend(['', f'theorem primitive_diameter {{S : Shape}} (hd : S.d={d}) (ha : 0<S.a) (hab : S.a<S.b)',
        '    (hbc : S.b<S.c) (hcd : S.c<S.d) (hp : content S.a S.b S.c S.d=1) :',
        '    PeriodicBound S.points :=',
        '  all_of_classes (classes_of_divisors (ds:=ds) (by decide) verified) hd ha hab hbc hcd hp',
        '', f'#print axioms {ns}.primitive_diameter', f'end {ns}', ''])
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('diameters', type=int, nargs='+')
    parser.add_argument('--out-dir', required=True, type=Path)
    args = parser.parse_args()
    if not all(4 <= d < 4096 for d in args.diameters):
        parser.error('supported diameters are 4..4095')
    args.out_dir.mkdir(exist_ok=True, parents=True)
    for d in sorted(set(args.diameters)):
        try:
            source = render(d)
        except ValueError as e:
            parser.exit(1, str(e) + '\n')
        path = args.out_dir / f'R2CompositeD{d}.lean'
        path.write_text(source)
        print(f'd={d} source_bytes={len(source.encode())} path={path}', flush=True)


if __name__ == '__main__':
    main()
