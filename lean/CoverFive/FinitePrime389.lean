import CoverFive.FiniteMixedOrbit
import CoverFive.FiniteBook

namespace CoverFive.Finite.Prime389

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def digit (z i : ℕ) := (z >>> (9*i))%512
private def inv (i : ℕ) := digit 0x1846140cc337a21bde6d8af1a945677d5ae78b7365715e251aae8a28cbb120fae4bc2293ca58f1906c15575ee35726ab1dba792ebc1d67f230f576161218e0274392c9783322a389f7f8ab451e3e191f8377566cc8af25c01011a185ccea5b0e9313262767fb69e22e3c4be7004810dc471d70d8e40a305d7424b67a01e86b31d1cc73002ccc0bc2d6e3f5ca1c238c5d4c4c148e9b1095aaa149f0fddc32501f911a117beab253564cbb5dc96aac1580a6102261368061a63e214eafeb30b43ca9277c13052b6bd1d9c684f53684676520b8d078b1ad29d39040160d02e96f0ada949a8dba664aba46120438a529902ab8d7c12f22dbf8f42c633a2c8668e5e43a7c7e595bec5400c1de974c3b05e5c6c820dcb5a0d1a6b6c07599cc7b6d968ea383100d829baa4fad2a0442a6b1272acb10b4c8952da442bf2459f73145e9c46511290d162a720f024d2b436ae9455a1a1e549c97cee5825b32daf8a2814c12e29ae0216a83d4e8ef65a1c00d367bd02a4c969c4e228491586decaa44fe0c9a4aca218a85f2c0266b0535ee14f9099dc0e77d83543089e83df33465d42c0d614c659c490d22c3ce38d89d5a928b1049d244130c0200 i
private def slope (i : ℕ) := digit 0x843c1c0d0602e150a04c2411088401e0f070381a0d06030180b0582c140a0500012090482422080402010000781c0e070381c0014068180c06030180c000e844160b058140a05028140a0500000300e070241209048581a04020100804020100804000002e130782c160b0581c0e070381c301105028140d0180c06030180c06030180c060300000001d0b850220e0702c160b040201008000341a05028140a050281400200b044180c0381c0e070380020090482412000582c1602010080402010080402010080402010080402010000000000003a190b84c2211078341a0b0582c16090482412100381c0e0703884180c060140a05028140a0500070240d06820100804020260b0582c06030180c06030180c06030180c0000000702c13080341a0a0502814070381c0e0700048160b0581008040201008040201000000e854220d0682412090485c1c05028140a0502814001a08040160b058180c06030180c00098341a070381c0e070003c100804020101904824120900028140a0502c160b008040201008040201008040201008040201008040201008040201008040201008040201008040000 i
private def bad : List ℕ := [43, 55, 64, 77, 96, 97, 111, 127, 128, 129, 155, 190, 191, 192, 193, 194, 216, 222, 233, 243, 257, 258, 259, 290, 291, 310, 311, 324, 333, 340, 350, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388]
private def raw : List (ℕ × ℕ) := [(64, 381), (243, 310), (243, 381), (310, 243), (381, 64), (381, 243)]

private theorem units : (List.range 389).all (fun k =>
    decide (k=0 ∨ (inv k*k)%389=1)) = true := by decide
private theorem singles : (List.range 389).all (fun k =>
    decide (k=0 ∨ k=1 ∨ k∈bad) || shortPass 389 1 k (slope k)) = true := by decide
private theorem pairs : bad.all (fun k => bad.all fun l =>
    decide (k=l ∨ (k,l)∈raw) || shortPass 389 k l ((inv k * slope ((inv k*l)%389))%389)) = true := by decide

private def AllLifts (k l : ℕ) : Prop :=
  ∀ S ∈ physicalLifts 389 k l, PeriodicBound S.points

private theorem lift0 : AllLifts 64 381 :=
  block_sound (shapes := physicalLifts 389 64 381) (width := 10) (data := 0x1684e000010100106897004020040d0100421c0c05400000000045900002000042684500000004110040a0003800000000000200b010000fc1f09804118011c001064a70003d138000a004010041d01201806) witnessBook_valid (by decide)

private theorem lift1 : AllLifts 243 310 :=
  block_sound (shapes := physicalLifts 389 243 310) (width := 10) (data := 0x80003800008140070100016c03004000100000400000082c40001c04010000340124400000260085a078000040000c9e06c0d00004068041480b000041400102c120016800000) witnessBook_valid (by decide)

private theorem lift2 : AllLifts 243 381 :=
  block_sound (shapes := physicalLifts 389 243 381) (width := 10) (data := 0x60305c02800114fe0041200c000040403001098740040100c00000074a0081740003000598000002e0000027c0005404000000000400400020040000002019028040b84503c64000032f015004042c4040001f2941503105) witnessBook_valid (by decide)

private theorem lift3 : AllLifts 310 243 :=
  block_sound (shapes := physicalLifts 389 310 243) (width := 10) (data := 0x1902c0000000010040b89f114000301215c174a0070000400c00020012f0fe0005d05c00098010040002c071d004010b103c010000001c0101003000005980807c001700129c060000405c450000000c070b0000010500408) witnessBook_valid (by decide)

private theorem lift4 : AllLifts 381 64 :=
  block_sound (shapes := physicalLifts 389 381 64) (width := 10) (data := 0x50004000009e004010040f000000980300050088080300000029148000000000000008040205c0001e00400034b10100002004030000e0040105b0280400c040340a24568) witnessBook_valid (by decide)

private theorem lift5 : AllLifts 381 243 :=
  block_sound (shapes := physicalLifts 389 381 243) (width := 10) (data := 0x1f0980405c00118010040121c000380100419008a50000102c01000000003d0e04e004040000d0006600400010230000001002000040205b01004138000a40a21c74000042640401c0f26800018450f806) witnessBook_valid (by decide)

private theorem raw_sound (k l : ℕ) (he : (k,l)∈raw) : AllLifts k l := by
  simp only [raw,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact lift0
  · exact lift1
  · exact lift2
  · exact lift3
  · exact lift4
  · exact lift5

/-- The modular stage has genuine misses under the original weak-reflection
convention. Their covers are included in the physical mask checks. -/
theorem genuine_residuals :
    sieve ⟨34,93,117,389⟩ = false ∧
    sieve ⟨124,175,179,389⟩ = false := by decide

/-- All 9,660,036 original integer shapes at diameter 389, with both orientations. -/
theorem full_diameter {S : Shape} (he : S.d=389) (ha : 0<S.a) (hab : S.a<S.b)
    (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points := by
  apply all_of_mixed_ratios 389 (by decide) ?_ bad ?_ raw ?_ raw_sound he ha hab hbc hcd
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

end CoverFive.Finite.Prime389
