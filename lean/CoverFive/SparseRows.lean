import CoverFive.FiniteEnumerator

namespace CoverFive.Finite

/-- Unordered, possibly redundant proposals for the positions of the set bits
of a mask. Inclusion suffices for exhaustive certificates. -/
def bitLabels : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bitLabels xs

theorem bitLabels_mem (xs : List ℕ) (i : ℕ) : (bitLabels xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bitLabels]
  | cons x xs ih =>
    simp only [bitLabels,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      List.mem_cons,ih]
    aesop

def containsBits (proposals required : ℕ) : Bool := (required &&& proposals) == required

theorem mem_of_contains {xs : List ℕ} {m i : ℕ} (ok : containsBits (bitLabels xs) m = true)
    (hi : m.testBit i = true) : i ∈ xs := by
  apply (bitLabels_mem xs i).mp
  have eqn : m &&& bitLabels xs = m := by simpa only [containsBits,beq_iff_eq] using ok
  have h := congrArg (fun z : ℕ => z.testBit i) eqn
  simpa only [Nat.testBit_and,hi,Bool.true_and] using h

/-- In a fixed (d,c,b) fiber a pair contains the physical coordinate a and a
catalogue index. The last deletion and primitivity can discharge a candidate
without reading its proposed witness. -/
structure SparseBranch where
  b : ℕ
  entries : List (ℕ × ℕ)

def sparseCheckEntry (row : ℕ → ℕ → ℕ) (lookup : ℕ → Mask) (limit d c b : ℕ)
    (entry : ℕ × ℕ) : Bool :=
  let a := entry.1
  let S := Shape.mk a b c d
  if 0<a ∧ (row (d-a) (c-a)).testBit (b-a) = true ∧ S.primitive=true then
    decide (entry.2<limit) && covered (lookup entry.2) S
  else true

def sparseCheckBranch (row : ℕ → ℕ → ℕ) (lookup : ℕ → Mask) (limit d c : ℕ)
    (branch : SparseBranch) : Bool :=
  containsBits (bitLabels (branch.entries.map Prod.fst)) (candidates row d branch.b c) &&
    branch.entries.all (sparseCheckEntry row lookup limit d c branch.b)

def sparseCheckFiber (row : ℕ → ℕ → ℕ) (lookup : ℕ → Mask) (limit d c : ℕ)
    (branches : List SparseBranch) : Bool :=
  containsBits (bitLabels (branches.map SparseBranch.b)) (row d c) &&
    branches.all (sparseCheckBranch row lookup limit d c)

/-- Kernel-checked sparse exhaustion. Two inclusions of natural-number bitsets
certify coverage of all b and a labels, including possibly empty rows. This
does not require a dense traversal of all 0 ≤ a < b < c for every diameter. -/
theorem sparseFiber_sound {row : ℕ → ℕ → ℕ} {lookup : ℕ → Mask} {limit : ℕ}
    (book : ∀ i<limit, (lookup i).Valid)
    {S : Shape} (ha : 0<S.a) (hp : S.primitive=true) (hrow : rowAdmits row S=true)
    {branches : List SparseBranch} (ok : sparseCheckFiber row lookup limit S.d S.c branches=true) :
    PeriodicBound S.points := by
  simp only [rowAdmits,Bool.and_eq_true] at hrow
  simp only [sparseCheckFiber,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨branch,hBranch,he⟩ := List.mem_map.mp (mem_of_contains ok.1 hrow.1.1)
  have hb := ok.2 branch hBranch
  simp only [sparseCheckBranch,Bool.and_eq_true,List.all_eq_true,he] at hb
  obtain ⟨entry,hEntry,heA⟩ := List.mem_map.mp (mem_of_contains hb.1 hrow.1.2)
  have hx := hb.2 entry hEntry
  have sr : Shape.mk S.a S.b S.c S.d = S := rfl
  simp only [sparseCheckEntry,heA,sr,ha,hrow.2,hp,and_self,if_true,Bool.and_eq_true,
    decide_eq_true_eq] at hx
  exact covered_sound (book _ hx.1) hx.2

theorem sparseDiameter_sound {row : ℕ → ℕ → ℕ}
    (spec : ∀ h x y, (row h y).testBit x=true ↔ x<y ∧ fourPass h x y=false)
    {lookup : ℕ → Mask} {limit d : ℕ} (book : ∀ i<limit, (lookup i).Valid)
    (branches : ℕ → List SparseBranch)
    (check : ∀ c<d, sparseCheckFiber row lookup limit d c (branches c)=true)
    {S : Shape} (hd : S.d=d) (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<d)
    (hgap : S.a≤S.d-S.c) (hp : S.primitive=true) : PeriodicBound S.points := by
  cases h : sieve S with
  | true => exact sieve_sound ha hab hbc (by omega) h
  | false =>
    exact sparseFiber_sound book ha hp ((rowAdmits_iff spec hab hbc hgap).mpr h)
      (by simpa only [hd] using check S.c hcd : sparseCheckFiber row lookup limit S.d S.c (branches S.c)=true)

end CoverFive.Finite
