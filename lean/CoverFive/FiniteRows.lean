import CoverFive.Finite

namespace CoverFive.Finite

/-- Encode exactly the true entries of a finite row; no width cap or machine
overflow. The induction also applies to externally refined dense bit rows. -/
def encodeRow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if p n then encodeRow p n ||| 2^n else encodeRow p n

theorem bit_encodeRow (p : ℕ → Bool) (n i : ℕ) :
    (encodeRow p n).testBit i = true ↔ i<n ∧ p i = true := by
  induction n with
  | zero => simp [encodeRow]
  | succ n ih =>
    by_cases hp : p n = true
    · rw [encodeRow, if_pos hp, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow]
      simp only [decide_eq_true_eq, ih]
      constructor
      · rintro (⟨h,t⟩|rfl)
        · exact ⟨by omega,t⟩
        · exact ⟨by omega,hp⟩
      · rintro ⟨h,t⟩
        by_cases he : n=i
        · exact Or.inr he
        · exact Or.inl ⟨by omega,t⟩
    · rw [encodeRow, if_neg hp, ih]
      constructor
      · rintro ⟨h,t⟩; exact ⟨by omega,t⟩
      · rintro ⟨h,t⟩
        have hne : i≠n := by intro e; exact hp (e ▸ t)
        exact ⟨by omega,t⟩

def failedRow (h y : ℕ) : ℕ := encodeRow (fun x => !(fourPass h x y)) y

theorem failedRow_correct (h x y : ℕ) :
    (failedRow h y).testBit x = true ↔ x<y ∧ fourPass h x y = false := by
  simp [failedRow,bit_encodeRow]

/-- For a fixed d,c,b, the bits for a in the intersection are precisely the
three simultaneous failure tests from T19. Two tests are performed outside
this reusable inner mask. Equal endpoint gaps are included. -/
def candidates (row : ℕ → ℕ → ℕ) (d b c : ℕ) : ℕ :=
  ((row d c &&& row d b) &&& row c b) &&& (2^(min b (d-c+1))-1)

theorem candidates_correct {row : ℕ → ℕ → ℕ}
    (spec : ∀ h x y, (row h y).testBit x = true ↔ x<y ∧ fourPass h x y = false)
    {a b c d : ℕ} (hbc : b<c) :
    (candidates row d b c).testBit a = true ↔
      a<b ∧ a≤d-c ∧ fourPass d a c=false ∧ fourPass d a b=false ∧ fourPass c a b=false := by
  have ht : a<b → a<c := fun h => h.trans hbc
  simp only [candidates,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    decide_eq_true_eq,spec,lt_min_iff,Nat.lt_succ_iff]
  tauto

def rowAdmits (row : ℕ → ℕ → ℕ) (S : Shape) : Bool :=
  (row S.d S.c).testBit S.b && (candidates row S.d S.b S.c).testBit S.a &&
    (row (S.d-S.a) (S.c-S.a)).testBit (S.b-S.a)

/-- Every original ordered, weak-reflection representative is rejected by
the sieve iff its bit survives the exact row intersection and both outer
tests. This is uniform in d, independent of the catalogue or its size. -/
theorem rowAdmits_iff {row : ℕ → ℕ → ℕ}
    (spec : ∀ h x y, (row h y).testBit x = true ↔ x<y ∧ fourPass h x y = false)
    {S : Shape} (ha : S.a<S.b) (hb : S.b<S.c) (hgap : S.a≤S.d-S.c) :
    rowAdmits row S = true ↔ sieve S = false := by
  simp only [rowAdmits,Bool.and_eq_true,candidates_correct spec hb,spec,sieve,Bool.or_eq_false_iff]
  have had : S.b-S.a < S.c-S.a := by omega
  tauto

theorem actual_rowAdmits_iff {S : Shape} (ha : S.a<S.b) (hb : S.b<S.c)
    (hgap : S.a≤S.d-S.c) : rowAdmits failedRow S = true ↔ sieve S = false :=
  rowAdmits_iff failedRow_correct ha hb hgap

end CoverFive.Finite
