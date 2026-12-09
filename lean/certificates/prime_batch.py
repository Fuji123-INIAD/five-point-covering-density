"""Generate a Lean module of original-domain, triangle-free ratio certificates.

Run after building CoverFive.FiniteOrbit. The output is independently
kernel-checked with lake env lean; Python's choice of primes, exceptions
and slopes supplies no facts to Lean.
"""
import argparse
import math
from pathlib import Path

from prime import blob


def is_prime(d):
    return d >= 2 and all(d % k for k in range(2, math.isqrt(d) + 1))


def find_tables(d):
    inverse = [0] + [pow(k, -1, d) for k in range(1, d)]
    first = [0] * d
    for k in range(2, d):
        for t in range(1, d // 11 + 1):
            r = (t * k) % d
            if r != t and 11 * r <= d:
                first[k] = t
                break
    bad = [k for k in range(2, d) if first[k] == 0]
    for k in bad:
        for l in bad:
            if k == l:
                continue
            t = (inverse[k] * first[(inverse[k] * l) % d]) % d
            r, s = (t * k) % d, (t * l) % d
            if r == s or 11 * max(r, s) > d:
                return None
    return inverse, first, bad


HEADER = '''import CoverFive.FiniteOrbit

namespace CoverFive.Finite.RatioBatch

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def digit (a : Array ℕ) (i : ℕ) : ℕ := (a[i/64]! >>> (12*(i%64)))%4096

private theorem ofChecks (d : ℕ) (hd : 0<d) (inv slope : ℕ → ℕ) (bad : List ℕ)
    (units : (List.range d).all (fun k => decide (k=0 ∨ (inv k*k)%d=1)) = true)
    (singles : (List.range d).all (fun k =>
      decide (k=0 ∨ k=1 ∨ k∈bad) || shortPass d 1 k (slope k)) = true)
    (pairs : bad.all (fun k => bad.all fun l =>
      decide (k=l) || shortPass d k l ((inv k * slope ((inv k*l)%d))%d)) = true)
    {S : Shape} (he : S.d=d) (ha : 0<S.a) (hab : S.a<S.b)
    (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points := by
  apply all_of_ratio_certificate d hd ?_ bad ?_ ?_ he ha hab hbc hcd
  · intro k hk hk'
    have h := List.all_eq_true.mp units k (List.mem_range.mpr hk')
    exact ⟨inv k,by simpa [Nat.ne_of_gt hk] using h⟩
  · intro k hk hk' hne
    have h := List.all_eq_true.mp singles k (List.mem_range.mpr hk')
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (hz|ho|hb)|hp
    · omega
    · contradiction
    · exact Or.inl hb
    · exact Or.inr (shortPass_sound hp)
  · intro k hk l hl hne
    have h := List.all_eq_true.mp (List.all_eq_true.mp pairs k hk) l hl
    exact shortPass_sound (by simpa [hne] using h)
'''


def render(d, tables):
    inv, first, bad = tables
    return f'''
namespace D{d}

private def inverseTable : Array ℕ := {blob(inv)}
private def slopeTable : Array ℕ := {blob(first)}
private def exceptions : List ℕ := {bad}

/-- All original increasing tuples of this exact diameter, before gcd or
reflection reductions. The premises used by the generic ratio proof are
recomputed by the kernel. -/
theorem full_diameter {{S : Shape}} (hd : S.d={d}) (ha : 0<S.a) (hab : S.a<S.b)
    (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points :=
  ofChecks {d} (by decide) (digit inverseTable) (digit slopeTable) exceptions
    (by decide) (by decide) (by decide) hd ha hab hbc hcd

#print axioms CoverFive.Finite.RatioBatch.D{d}.full_diameter
end D{d}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--diameters', type=int, nargs='+')
    source.add_argument('--range', type=int, nargs=2, metavar=('FIRST', 'LAST'))
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    if args.range:
        lo, hi = args.range
        if not 4 <= lo <= hi <= 4096:
            parser.error('inclusive range must lie in 4..4096 (12-bit witness format)')
        requested = range(lo, hi + 1)
    else:
        requested = sorted(set(args.diameters))
        if not all(4 <= d <= 4096 for d in requested):
            parser.error('diameters must lie in 4..4096 (12-bit witness format)')
    proofs = []
    skipped = []
    triples = 0
    for d in requested:
        tables = find_tables(d) if is_prime(d) else None
        if tables is None:
            if args.diameters:
                parser.error(f'diameter {d} has no requested prime ratio certificate')
            skipped.append(d)
            continue
        proofs.append(render(d, tables))
        triples += math.comb(d - 1, 3)
        print(f'd={d} exceptions={len(tables[2])} original_triples={math.comb(d-1,3)}')
    if not proofs:
        parser.error('no qualifying diameters; no file has been written')
    args.out.write_text(HEADER + ''.join(proofs) + '\nend CoverFive.Finite.RatioBatch\n')
    print(f'diameters={len(proofs)} skipped={len(skipped)} original_triples={triples} '
          f'source_bytes={args.out.stat().st_size}')


if __name__ == '__main__':
    main()
