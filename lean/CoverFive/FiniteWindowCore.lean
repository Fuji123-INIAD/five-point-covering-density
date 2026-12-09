import CoverFive.FiniteEnumerator
import CoverFive.FiniteWindowCache
import CoverFive.FiniteWindowBook

namespace CoverFive.Finite

/-- A record block has fixed `d,c`. Each 12-bit label stores `a + 64*b`;
9-bit keys select independently validated period/center masks. -/
structure WindowPiece where
  count : ℕ
  labels : ℕ
  keys : ℕ

def WindowPiece.points (p : WindowPiece) (d c : ℕ) : List Shape :=
  (unpack 12 p.count p.labels).map fun z => ⟨z%64,z/64,c,d⟩

/-- Exactly the c-th summand of `residualsAt`, with its full five-deletion sieve. -/
def windowFiber (d c : ℕ) (row : ℕ → ℕ → ℕ) : List Shape :=
  (List.range c).flatMap fun b =>
    if (row d c).testBit b then
      ((List.range (min b (d-c+1))).filter fun a =>
        decide (0<a) && (candidates row d b c).testBit a &&
        (row (d-a) (c-a)).testBit (b-a) && (Shape.mk a b c d).primitive).map
        fun a => ⟨a,b,c,d⟩
    else []

def windowPieceGood (d c : ℕ) (p : WindowPiece) : Bool :=
  decide (p.labels < 2^(12*p.count) ∧ windowFiber d c windowRow = p.points d c) &&
    checkBlock windowMask windowBookSize 9 (p.points d c) p.keys

def windowInput (d : ℕ) (pieces : ℕ → WindowPiece) : List Shape :=
  (List.range d).flatMap fun c => (pieces c).points d c

private theorem flatMapValues {α β : Type} {f g : α → List β} (L : List α)
    (h : ∀ i ∈ L, f i = g i) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun i hi => h i (by simp [hi]))]

/-- An equality of lists certifies order, multiplicities and exact labels. The
second conclusion provides a physical periodic covering on that entire domain. -/
theorem window_of_checked {d : ℕ} {pieces : ℕ → WindowPiece}
    (ok : (List.range d).all (fun c => windowPieceGood d c (pieces c)) = true) :
    residualsAt d failedRow = windowInput d pieces ∧
    ∀ S ∈ residualsAt d failedRow, PeriodicBound S.points := by
  have good (c : ℕ) (hc : c ∈ List.range d) := List.all_eq_true.mp ok c hc
  have eqn : residualsAt d failedRow = windowInput d pieces := by
    rw [← windowRow_eq]
    change (List.range d).flatMap (fun c => windowFiber d c windowRow) = _
    apply flatMapValues
    intro c hc
    have hh := good c hc
    simp only [windowPieceGood,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.2
  refine ⟨eqn,?_⟩
  rw [eqn]
  intro S hS
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hS
  have hh := good c hc
  simp only [windowPieceGood,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact block_sound windowMask_valid hh.2 S hm

end CoverFive.Finite
