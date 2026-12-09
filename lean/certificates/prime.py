"""Suggest short slope certificates for a complete prime diameter domain.
Lean rechecks all nonzero inverses, all first ratios and every exceptional
pair. The geometric theorem refers to the original integer coordinates.
"""
import sys
from pathlib import Path

def positive(d,x,y):
    for t in range(1,d):
        u,v=t*x%d,t*y%d
        if u!=v and 11*max(u,v)<=d: return t
    return 0

def blob(values):
    width=12
    if any(not (0<=v<2**width) for v in values): raise ValueError('excess width')
    return '#[\n'+',\n'.join('0x'+format(sum(v<<(width*i) for i,v in enumerate(values[start:start+64])),'x') for start in range(0,len(values),64))+']'

def write(d):
    inv=[0]+[pow(i,-1,d) for i in range(1,d)]
    first=[0,0]+[positive(d,1,k) for k in range(2,d)]
    bad=[k for k in range(2,d) if not first[k]]
    cross=[positive(d,k,l) if k!=l else 0 for k in bad for l in bad]
    if any(t==0 for (k,l),t in zip(((k,l) for k in bad for l in bad),cross) if k!=l): raise ValueError('unresolved triangle')
    out=Path(__file__).resolve().parents[1]/'CoverFive'/f'FinitePrime{d}.lean'
    out.write_text(f'''import CoverFive.FiniteOrbit

namespace CoverFive.Finite.Prime{d}

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def digit (a : Array ℕ) (i : ℕ) : ℕ := (a[i/64]! >>> (12*(i%64)))%4096
private def inverses : Array ℕ := {blob(inv)}
private def firstSlopes : Array ℕ := {blob(first)}
private def exceptions : List ℕ := {bad}
private def pairSlopes : Array ℕ := {blob(cross)}
private def pairSlope (k l : ℕ) :=
  digit pairSlopes (exceptions.idxOf k * exceptions.length + exceptions.idxOf l)

theorem unitCheck : (List.range {d}).all (fun k =>
    decide (k=0 ∨ (digit inverses k*k)%{d}=1)) = true := by decide

theorem firstCheck : (List.range {d}).all (fun k =>
    decide (k=0 ∨ k=1 ∨ k∈exceptions) || shortPass {d} 1 k (digit firstSlopes k)) = true := by decide

theorem pairCheck : exceptions.all (fun k => exceptions.all fun l =>
    decide (k=l) || shortPass {d} k l (pairSlope k l)) = true := by decide

/-- Every strictly ordered original five-point set at this diameter has a
periodic integer cover of density at most 3/11. Both orientations are included.
The proof checks O(d) first ratios and the exceptional pairs only. -/
theorem full_diameter {{S : Shape}} (hD : S.d = {d}) (ha : 0<S.a) (hab : S.a<S.b)
    (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points := by
  apply all_of_ratio_certificate {d} (by decide) ?_ exceptions ?_ ?_ hD ha hab hbc hcd
  · intro k hk hk'
    have h := List.all_eq_true.mp unitCheck k (List.mem_range.mpr hk')
    exact ⟨digit inverses k,by simpa [Nat.ne_of_gt hk] using h⟩
  · intro k hk hk' hne
    have h := List.all_eq_true.mp firstCheck k (List.mem_range.mpr hk')
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (hz|ho|hb)|hp
    · omega
    · contradiction
    · exact Or.inl hb
    · exact Or.inr (shortPass_sound hp)
  · intro k hk l hl hne
    have h := List.all_eq_true.mp (List.all_eq_true.mp pairCheck k hk) l hl
    exact shortPass_sound (by simpa [hne] using h)

end CoverFive.Finite.Prime{d}
''')
    print(f'd={d} out={out.stat().st_size} exceptions={len(bad)} pairs={len(cross)} nontrivial={sum(bool(t) for t in cross)}')
if __name__=='__main__':
    write(int(sys.argv[1]) if len(sys.argv)>1 else 2659)
