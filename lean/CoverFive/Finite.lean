import CoverFive.Basic
import Mathlib.Tactic

/-! Kernel-checkable cyclic masks. Every accepted bit corresponds to a
physical translate in the infinite integer lattice. A search program may
suggest masks and their indices but supplies no proof assumptions. -/
namespace CoverFive.Finite

structure Shape where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr, Inhabited

def Shape.points (S : Shape) : Finset ℤ := {0, (S.a : ℤ), (S.b : ℤ), (S.c : ℤ), (S.d : ℤ)}

structure Mask where
  period : ℕ
  bits : ℕ
  deriving DecidableEq, Repr, Inhabited

def Mask.centers (w : Mask) : Finset ℕ :=
  (Finset.range w.period).filter (fun i => w.bits.testBit i = true)

def Mask.Valid (w : Mask) : Prop :=
  0 < w.period ∧ w.bits < 2 ^ w.period ∧ 11 * w.centers.card ≤ 3 * w.period

instance (w : Mask) : Decidable w.Valid := by unfold Mask.Valid; infer_instance

def rot (q m s : ℕ) : ℕ := (m <<< (s % q)) ||| (m >>> (q - s % q))

/-- Bits above q positions may be present in a rotation. The final AND discards them. -/
def covered (w : Mask) (S : Shape) : Bool :=
  let q := w.period
  let m := w.bits
  let full := 2^q - 1
  let hit := (((m ||| rot q m S.a) ||| rot q m S.b) ||| rot q m S.c) ||| rot q m S.d
  (hit &&& full) == full

private theorem rot_sound (w : Mask) (hw : w.Valid) {r : ℕ} (hr : r < w.period)
    {s : ℕ} (hbit : (rot w.period w.bits s).testBit r = true) :
    (((r : ℤ) - s) % (w.period : ℤ)).toNat ∈ w.centers := by
  let t := s % w.period
  have ht : t < w.period := Nat.mod_lt _ hw.1
  have red : ((r : ℤ) - s) % (w.period : ℤ) = ((r : ℤ) - (t : ℤ)) % w.period := by
    dsimp [t]
    simp
  rw [red]
  have hb : ((decide (r ≥ t) && w.bits.testBit (r-t)) ||
      w.bits.testBit ((w.period - t)+r)) = true := by
    simpa only [rot, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight] using hbit
  by_cases htr : t ≤ r
  · have hm : w.bits.testBit ((w.period-t)+r) = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hw.2.1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hsmall := Int.emod_eq_of_lt (a := (r:ℤ)-(t:ℤ)) (b := (w.period:ℤ)) (by omega) (by omega)
    rw [hsmall]
    have hx : ((r:ℤ)-(t:ℤ)).toNat = r-t := by omega
    simp only [hx, Mask.centers, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa [htr, hm] using hb⟩
  · have hwrap : ((r:ℤ)-(t:ℤ)) % w.period = (w.period:ℤ)-(t:ℤ)+r := by
      rw [Int.emod_eq_add_self_emod]
      apply Eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
      omega
    rw [hwrap]
    have hx : ((w.period:ℤ)-(t:ℤ)+r).toNat = (w.period-t)+r := by omega
    simp only [hx, Mask.centers, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa [htr] using hb⟩

theorem covered_sound {w : Mask} {S : Shape} (hw : w.Valid) (h : covered w S = true) :
    PeriodicBound S.points := by
  refine ⟨w.period, hw.1, w.centers, Finset.filter_subset _ _, hw.2.2, ?_⟩
  apply covers_of_residues hw.1
  intro r hr
  have hr' := Finset.mem_range.mp hr
  simp only [covered, beq_iff_eq] at h
  have hbit := congrArg (fun z : ℕ => z.testBit r) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hr', Bool.and_true, Bool.or_eq_true] at hbit
  rcases hbit with (((h0 | ha) | hb) | hc) | hd
  · exact ⟨0, by simp [Shape.points], by
      simpa [Mask.centers, hr', Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ r) (by omega : (r:ℤ) < w.period)] using h0⟩
  · exact ⟨S.a, by simp [Shape.points], rot_sound w hw hr' ha⟩
  · exact ⟨S.b, by simp [Shape.points], rot_sound w hw hr' hb⟩
  · exact ⟨S.c, by simp [Shape.points], rot_sound w hw hr' hc⟩
  · exact ⟨S.d, by simp [Shape.points], rot_sound w hw hr' hd⟩

/-- A bad row number or extra/missing rows reject the whole chunk. The
independently defined first list determines precisely which shapes are proved. -/
def checkRows (book : Array Mask) : List Shape → List ℕ → Bool
  | [], [] => true
  | S::ss, i::is =>
      if h : i < book.size then covered book[i] S && checkRows book ss is else false
  | _, _ => false

theorem checkRows_sound (book : Array Mask) (hv : ∀ i : Fin book.size, (book[i.val]).Valid)
    {ss : List Shape} {ids : List ℕ} (h : checkRows book ss ids = true) :
    ∀ S ∈ ss, PeriodicBound S.points := by
  induction ss generalizing ids with
  | nil => simp
  | cons a as ih =>
    cases ids with
    | nil => simp [checkRows] at h
    | cons i is =>
      by_cases hi : i < book.size
      · simp only [checkRows, dif_pos hi, Bool.and_eq_true] at h
        intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · subst s
          exact covered_sound (hv ⟨i,hi⟩) h.1
        · exact ih h.2 s hs
      · simp [checkRows, hi] at h

/-- Lexicographic enumeration of all increasing positive triples below d;
no gcd or reflection assumption is imposed. -/
def atDiameter (d : ℕ) : List Shape :=
  (List.range d).flatMap fun c => (List.range c).flatMap fun b =>
    (List.range b).filterMap fun a => if 0<a then some ⟨a,b,c,d⟩ else none

theorem mem_atDiameter {S : Shape} {d : ℕ} :
    S ∈ atDiameter d ↔ 0 < S.a ∧ S.a < S.b ∧ S.b < S.c ∧ S.c < d ∧ S.d = d := by
  cases S with
  | mk a b c k =>
    unfold atDiameter
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨z, hz, y, hy, x, hx, he⟩
      split at he
      · simp only [Option.some.injEq, Shape.mk.injEq] at he
        obtain ⟨rfl,rfl,rfl,rfl⟩ := he
        exact ⟨by assumption, hx, hy, hz, rfl⟩
      · contradiction
    · rintro ⟨ha,hab,hbc,hcd,rfl⟩
      exact ⟨c,hcd,b,hbc,a,hab,by simp [ha]⟩

/-- T19's four-point residue test, including all five possible deletions.
The analytic implication from each successful test to a covering is a
separate mathematical claim. -/
def slopePass (h x y t : ℕ) : Bool :=
  let r := (t*x)%h
  let s := (t*y)%h
  decide (r ≠ s ∧ 11 * max r s ≤ h)

def fourPass (h x y : ℕ) : Bool := (List.range h).any (slopePass h x y)

def sieve (S : Shape) : Bool :=
  (((fourPass (S.d-S.a) (S.b-S.a) (S.c-S.a) || fourPass S.d S.b S.c) ||
    fourPass S.d S.a S.c) || fourPass S.d S.a S.b) || fourPass S.c S.a S.b

theorem fourPass_iff {h x y : ℕ} :
    fourPass h x y = true ↔ ∃ t < h, (t*x)%h ≠ (t*y)%h ∧
      11 * max ((t*x)%h) ((t*y)%h) ≤ h := by simp [fourPass, slopePass]

/-- Reusable logical split: both discharges must have been proved on the
original domain. A list of successful residuals alone does not suffice. -/
theorem partition {D : Shape → Prop} {P : Shape → Prop}
    (pos : ∀ S, D S → sieve S = true → P S)
    (neg : ∀ S, D S → sieve S = false → P S) : ∀ S, D S → P S := by
  intro S hS
  cases he : sieve S with
  | true => exact pos S hS he
  | false => exact neg S hS he

/-- Little-endian fixed-width natural digits used in the generated index
stream. The shape enumeration determines the required number of rows. -/
def unpack (width length payload : ℕ) : List ℕ :=
  (List.range length).map fun i => (payload >>> (width*i)) % (2^width)

def unpackBlocks (width : ℕ) (blocks : List (ℕ × ℕ)) : List ℕ :=
  blocks.flatMap fun p => unpack width p.1 p.2

def fixedRow (a b d first count : ℕ) : List Shape :=
  (List.range count).map fun i => ⟨a,b,first+i,d⟩

theorem mem_fixedRow (a b d first count c : ℕ) (lo : first ≤ c) (hi : c < first+count) :
    (⟨a,b,c,d⟩ : Shape) ∈ fixedRow a b d first count := by
  apply List.mem_map.mpr
  exact ⟨c-first,List.mem_range.mpr (by omega), by simp [Nat.add_sub_of_le lo]⟩

end CoverFive.Finite
