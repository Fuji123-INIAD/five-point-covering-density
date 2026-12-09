"""Generate the d=389 mixed certificate, checked on original physical tuples."""
import itertools
import math
import re
from pathlib import Path

from prime import positive

BASE = Path(__file__).resolve().parents[1]
D = 389


def pack(items, width):
    return hex(sum(k << (width*i) for i, k in enumerate(items)))


def load_book():
    source = (BASE / 'CoverFive' / 'FiniteBook.lean').read_text()
    data = int(re.search(r'witnessData : ℕ := (0x[0-9a-f]+)', source)[1], 16)
    entries = [(data >> (64*i)) % (1 << 64) for i in range(637)]
    return [(v % 64, v // 64) for v in entries]


def choose(book, shape):
    for i, (q, mask) in enumerate(book):
        hit = mask
        for x in shape:
            t = x % q
            hit |= (mask << t) | (mask >> (q-t))
        if hit & ((1 << q)-1) == (1 << q)-1:
            return i
    raise ValueError(f'uncovered physical tuple {shape}')


def main():
    d = D
    book = load_book()
    inv = [0] + [pow(k, -1, d) for k in range(1, d)]
    first = [0, 0] + [positive(d, 1, k) for k in range(2, d)]
    bad = [k for k in range(2,d) if first[k] == 0]
    raw = []
    for k, l in itertools.permutations(bad, 2):
        t = inv[k]*first[(inv[k]*l)%d]%d
        r, s = t*k%d, t*l%d
        if r == s or 11*max(r,s) > d:
            raw.append((k,l))
    header = f'''import CoverFive.FiniteMixedOrbit
import CoverFive.FiniteBook

namespace CoverFive.Finite.Prime{d}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def digit (z i : ℕ) := (z >>> (9*i))%512
private def inv (i : ℕ) := digit {pack(inv,9)} i
private def slope (i : ℕ) := digit {pack(first,9)} i
private def bad : List ℕ := {bad}
private def raw : List (ℕ × ℕ) := {raw}

private theorem units : (List.range {d}).all (fun k =>
    decide (k=0 ∨ (inv k*k)%{d}=1)) = true := by decide
private theorem singles : (List.range {d}).all (fun k =>
    decide (k=0 ∨ k=1 ∨ k∈bad) || shortPass {d} 1 k (slope k)) = true := by decide
private theorem pairs : bad.all (fun k => bad.all fun l =>
    decide (k=l ∨ (k,l)∈raw) || shortPass {d} k l ((inv k * slope ((inv k*l)%{d}))%{d})) = true := by decide

private def AllLifts (k l : ℕ) : Prop :=
  ∀ S ∈ physicalLifts {d} k l, PeriodicBound S.points
'''
    leaves = []
    total = 0
    used = set()
    residuals = []
    for n,(k,l) in enumerate(raw):
        rows = [(a,a*k%d,a*l%d,d) for a in range(1,d) if a < a*k%d < a*l%d]
        keys = [choose(book,s) for s in rows]
        total += len(rows)
        used.update(keys)
        for a,b,c,d in rows:
            if a<=d-c and not positive(c,a,b) and not positive(d-a,b-a,c-a):
                residuals.append((a,b,c,d))
        leaves.append(f'private theorem lift{n} : AllLifts {k} {l} :=\n'
                      f'  block_sound (shapes := physicalLifts {d} {k} {l}) (width := 10) '
                      f'(data := {pack(keys,10)}) witnessBook_valid (by decide)\n')
    cases=' | '.join('⟨rfl,rfl⟩' for _ in raw)
    branches='\n'.join(f'  · exact lift{n}' for n in range(len(raw)))
    tail=f'''
private theorem raw_sound (k l : ℕ) (he : (k,l)∈raw) : AllLifts k l := by
  simp only [raw,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
  rcases he with {cases}
{branches}

/-- The modular stage has genuine misses under the original weak-reflection
convention. Their covers are included in the physical mask checks. -/
theorem genuine_residuals :
    '''+' ∧\n    '.join(f'sieve ⟨{a},{b},{c},{d}⟩ = false' for a,b,c,d in sorted(residuals))+''' := by decide
'''
    tail+=f'''
/-- All {math.comb(d-1,3):,} original integer shapes at diameter {d}, with both orientations. -/
theorem full_diameter {{S : Shape}} (he : S.d={d}) (ha : 0<S.a) (hab : S.a<S.b)
    (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points := by
  apply all_of_mixed_ratios {d} (by decide) ?_ bad ?_ raw ?_ raw_sound he ha hab hbc hcd
  · intro k hk hk'
    have z := List.all_eq_true.mp units k (List.mem_range.mpr hk')
    exact ⟨inv k,by simpa [Nat.ne_of_gt hk] using z⟩
  · intro k hk hk' hne
    have z := List.all_eq_true.mp singles k (List.mem_range.mpr hk')
    simp only [Bool.or_eq_true,decide_eq_true_eq] at z
    rcases z with (hz|ho|hb)|hp
    · omega
    · contradiction
    · exact Or.inl hb
    · exact Or.inr (shortPass_sound hp)
  · intro k hk l hl hne
    have z := List.all_eq_true.mp (List.all_eq_true.mp pairs k hk) l hl
    simp only [Bool.or_eq_true,decide_eq_true_eq] at z
    rcases z with (hz|hr)|hp
    · contradiction
    · exact Or.inl hr
    · exact Or.inr (shortPass_sound hp)

end CoverFive.Finite.Prime{d}
'''
    path=BASE/'CoverFive'/f'FinitePrime{d}.lean'
    path.write_text(header+'\n'+'\n'.join(leaves)+tail)
    print(f'd={d} bad={len(bad)} raw_pairs={len(raw)} physical_lifts={total} '
          f'keys={len(used)} original={math.comb(d-1,3)} residual_examples={residuals}')


if __name__ == '__main__':
    main()
