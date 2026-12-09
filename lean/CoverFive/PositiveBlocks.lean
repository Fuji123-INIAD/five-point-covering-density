import CoverFive.FiniteBlock

/-! Explicit positive witness rows supplied to the optional full-stream checker.
A closed leaf includes all four physical coordinates, not just residues mod q. -/
namespace CoverFive.Finite.PositiveBlocks

def decode (z : ℕ) : Shape :=
  ⟨z%4096, (z >>> 12)%4096, (z >>> 24)%4096, z >>> 36⟩

def rows (count bits : ℕ) : List Shape := (unpack 48 count bits).map decode

private theorem rows_length (count bits : ℕ) : (rows count bits).length = count := by
  simp [rows, unpack]

def checkedPart (w : Mask) (count bits : ℕ) (hw : w.Valid)
    (hc : (rows count bits).all (covered w) = true) : CertifiedPart :=
  ⟨rows count bits, fun S hs => covered_sound hw (List.all_eq_true.mp hc S hs)⟩

theorem checkedPart_length (w : Mask) (count bits : ℕ) (hw hc) :
    (checkedPart w count bits hw hc).inputs.length = count := rows_length count bits

end CoverFive.Finite.PositiveBlocks
