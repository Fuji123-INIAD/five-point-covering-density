import CoverFive.FiniteBook

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem r64_8_0 : RowBound 64 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x3034040600d00c110480600c0e02806018040200d0100804403) witnessBook_valid (by decide)
private theorem top64_8 : TopBound 64 8 9 := singleTop r64_8_0
private theorem r64_9_0 : RowBound 64 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x6cd60a4ca04d7009800034ca12c0012d96328000e04b005960a41a2c00d1b00007042) witnessBook_valid (by decide)
private theorem top64_9 : TopBound 64 9 10 := singleTop r64_9_0
private theorem r64_10_0 : RowBound 64 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x50000e1be2c00024414034140500d0501403415000ca0100d000080080601014020000f40d0200d050170000d) witnessBook_valid (by decide)
private theorem top64_10 : TopBound 64 10 11 := singleTop r64_10_0
private theorem r64_11_0 : RowBound 64 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x501e078005a0260f4000781e0001e2c0b00002300c1e0781e064030781e0340100c0d078001dc060e0001dc1b000290640d2b4032c000) witnessBook_valid (by decide)
private theorem top64_11 : TopBound 64 11 12 := singleTop r64_11_0
private theorem r64_12_0 : RowBound 64 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x781e078014b0266fc2605c03010040441500c08034060040d09808018030083202c0f010010380d1441400c32) witnessBook_valid (by decide)
private theorem r64_12_10 : RowBound 64 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x142c0030057e0981900c330c814034140080d0501403414) witnessBook_valid (by decide)
private theorem top64_12 : TopBound 64 12 13 := singleTop (joinRows r64_12_0 r64_12_10)
private theorem r64_13_0 : RowBound 64 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x340f0180d0203805400018060340000c060180000c49034120e0040340d0040005003) witnessBook_valid (by decide)
private theorem r64_13_9 : RowBound 64 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0xc0d00415034030100d05019004000e01e00c001480d0c40014838050000117e034000e00d0780d0781e004380e052) witnessBook_valid (by decide)
private theorem top64_13 : TopBound 64 13 14 := singleTop (joinRows r64_13_0 r64_13_9)
private theorem r64_14_0 : RowBound 64 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x98060180806808044060000607c0d00006018060180601c000480f3cc020387700014) witnessBook_valid (by decide)
private theorem r64_14_9 : RowBound 64 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0x500005d960200001812034000e0141dc021dc110480603c0e114021dc1a0001e07806000481144500074050040180c0082905c1449c00018451140011451) witnessBook_valid (by decide)
private theorem top64_14 : TopBound 64 14 15 := singleTop (joinRows r64_14_0 r64_14_9)
private theorem r64_15_0 : RowBound 64 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0xf0348701806018001d0060180010c070000b0040d1c40d03800) witnessBook_valid (by decide)
private theorem r64_15_8 : RowBound 64 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0xe10c080000801806000436e00d0000d034000340d018000340d034000340105199010060180b11401034321284a0781e12843004450344a0000d12c07000450200d0009612c0016c5b16c00070040480a1280803404) witnessBook_valid (by decide)
private theorem top64_15 : TopBound 64 15 16 := singleTop (joinRows r64_15_0 r64_15_8)

theorem span64_8 : TopBound 64 8 16 := (joinTops (joinTops (joinTops top64_8 top64_9) (joinTops top64_10 top64_11)) (joinTops (joinTops top64_12 top64_13) (joinTops top64_14 top64_15)))

end CoverFive.Finite
