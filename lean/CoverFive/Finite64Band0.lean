import CoverFive.FiniteBook

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem r64_0_0 : RowBound 64 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top64_0 : TopBound 64 0 1 := singleTop r64_0_0
private theorem r64_1_0 : RowBound 64 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top64_1 : TopBound 64 1 2 := singleTop r64_1_0
private theorem r64_2_0 : RowBound 64 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top64_2 : TopBound 64 2 3 := singleTop r64_2_0
private theorem r64_3_0 : RowBound 64 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top64_3 : TopBound 64 3 4 := singleTop r64_3_0
private theorem r64_4_0 : RowBound 64 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0xd0380d) witnessBook_valid (by decide)
private theorem top64_4 : TopBound 64 4 5 := singleTop r64_4_0
private theorem r64_5_0 : RowBound 64 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x1c0d0040003c04) witnessBook_valid (by decide)
private theorem top64_5 : TopBound 64 5 6 := singleTop r64_5_0
private theorem r64_6_0 : RowBound 64 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x300001808018020180300038) witnessBook_valid (by decide)
private theorem top64_6 : TopBound 64 6 7 := singleTop r64_6_0
private theorem r64_7_0 : RowBound 64 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x3c0303400034060000d004060180d00c00) witnessBook_valid (by decide)
private theorem top64_7 : TopBound 64 7 8 := singleTop r64_7_0

theorem span64_0 : TopBound 64 0 8 := (joinTops (joinTops (joinTops top64_0 top64_1) (joinTops top64_2 top64_3)) (joinTops (joinTops top64_4 top64_5) (joinTops top64_6 top64_7)))

end CoverFive.Finite
