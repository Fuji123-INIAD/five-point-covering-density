import CoverFive.FiniteBook

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem r4_0_0 : RowBound 4 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top4_0 : TopBound 4 0 1 := singleTop r4_0_0
private theorem r4_1_0 : RowBound 4 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top4_1 : TopBound 4 1 2 := singleTop r4_1_0
private theorem r4_2_0 : RowBound 4 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top4_2 : TopBound 4 2 3 := singleTop r4_2_0
private theorem r4_3_0 : RowBound 4 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top4_3 : TopBound 4 3 4 := singleTop r4_3_0

theorem span4_0 : TopBound 4 0 4 := (joinTops (joinTops top4_0 top4_1) (joinTops top4_2 top4_3))
private theorem r5_0_0 : RowBound 5 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top5_0 : TopBound 5 0 1 := singleTop r5_0_0
private theorem r5_1_0 : RowBound 5 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top5_1 : TopBound 5 1 2 := singleTop r5_1_0
private theorem r5_2_0 : RowBound 5 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top5_2 : TopBound 5 2 3 := singleTop r5_2_0
private theorem r5_3_0 : RowBound 5 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top5_3 : TopBound 5 3 4 := singleTop r5_3_0
private theorem r5_4_0 : RowBound 5 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x401) witnessBook_valid (by decide)
private theorem top5_4 : TopBound 5 4 5 := singleTop r5_4_0

theorem span5_0 : TopBound 5 0 5 := (joinTops (joinTops top5_0 top5_1) (joinTops top5_2 (joinTops top5_3 top5_4)))
private theorem r6_0_0 : RowBound 6 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top6_0 : TopBound 6 0 1 := singleTop r6_0_0
private theorem r6_1_0 : RowBound 6 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top6_1 : TopBound 6 1 2 := singleTop r6_1_0
private theorem r6_2_0 : RowBound 6 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top6_2 : TopBound 6 2 3 := singleTop r6_2_0
private theorem r6_3_0 : RowBound 6 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top6_3 : TopBound 6 3 4 := singleTop r6_3_0
private theorem r6_4_0 : RowBound 6 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x200002) witnessBook_valid (by decide)
private theorem top6_4 : TopBound 6 4 5 := singleTop r6_4_0
private theorem r6_5_0 : RowBound 6 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x20040000001) witnessBook_valid (by decide)
private theorem top6_5 : TopBound 6 5 6 := singleTop r6_5_0

theorem span6_0 : TopBound 6 0 6 := (joinTops (joinTops top6_0 (joinTops top6_1 top6_2)) (joinTops top6_3 (joinTops top6_4 top6_5)))
private theorem r7_0_0 : RowBound 7 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top7_0 : TopBound 7 0 1 := singleTop r7_0_0
private theorem r7_1_0 : RowBound 7 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top7_1 : TopBound 7 1 2 := singleTop r7_1_0
private theorem r7_2_0 : RowBound 7 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top7_2 : TopBound 7 2 3 := singleTop r7_2_0
private theorem r7_3_0 : RowBound 7 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top7_3 : TopBound 7 3 4 := singleTop r7_3_0
private theorem r7_4_0 : RowBound 7 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x100400) witnessBook_valid (by decide)
private theorem top7_4 : TopBound 7 4 5 := singleTop r7_4_0
private theorem r7_5_0 : RowBound 7 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x4000040000800) witnessBook_valid (by decide)
private theorem top7_5 : TopBound 7 5 6 := singleTop r7_5_0
private theorem r7_6_0 : RowBound 7 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x4020000100000) witnessBook_valid (by decide)
private theorem top7_6 : TopBound 7 6 7 := singleTop r7_6_0

theorem span7_0 : TopBound 7 0 7 := (joinTops (joinTops top7_0 (joinTops top7_1 top7_2)) (joinTops (joinTops top7_3 top7_4) (joinTops top7_5 top7_6)))
private theorem r8_0_0 : RowBound 8 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top8_0 : TopBound 8 0 1 := singleTop r8_0_0
private theorem r8_1_0 : RowBound 8 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top8_1 : TopBound 8 1 2 := singleTop r8_1_0
private theorem r8_2_0 : RowBound 8 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top8_2 : TopBound 8 2 3 := singleTop r8_2_0
private theorem r8_3_0 : RowBound 8 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top8_3 : TopBound 8 3 4 := singleTop r8_3_0
private theorem r8_4_0 : RowBound 8 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x501003) witnessBook_valid (by decide)
private theorem top8_4 : TopBound 8 4 5 := singleTop r8_4_0
private theorem r8_5_0 : RowBound 8 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x18060040001806) witnessBook_valid (by decide)
private theorem top8_5 : TopBound 8 5 6 := singleTop r8_5_0
private theorem r8_6_0 : RowBound 8 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x240001808018020180600007) witnessBook_valid (by decide)
private theorem top8_6 : TopBound 8 6 7 := singleTop r8_6_0
private theorem r8_7_0 : RowBound 8 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0xc0603000010060000b0040600c0802800) witnessBook_valid (by decide)
private theorem top8_7 : TopBound 8 7 8 := singleTop r8_7_0

theorem span8_0 : TopBound 8 0 8 := (joinTops (joinTops (joinTops top8_0 top8_1) (joinTops top8_2 top8_3)) (joinTops (joinTops top8_4 top8_5) (joinTops top8_6 top8_7)))
private theorem r9_0_0 : RowBound 9 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top9_0 : TopBound 9 0 1 := singleTop r9_0_0
private theorem r9_1_0 : RowBound 9 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top9_1 : TopBound 9 1 2 := singleTop r9_1_0
private theorem r9_2_0 : RowBound 9 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top9_2 : TopBound 9 2 3 := singleTop r9_2_0
private theorem r9_3_0 : RowBound 9 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top9_3 : TopBound 9 3 4 := singleTop r9_3_0
private theorem r9_4_0 : RowBound 9 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x380d) witnessBook_valid (by decide)
private theorem top9_4 : TopBound 9 4 5 := singleTop r9_4_0
private theorem r9_5_0 : RowBound 9 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x4010040003c04) witnessBook_valid (by decide)
private theorem top9_5 : TopBound 9 5 6 := singleTop r9_5_0
private theorem r9_6_0 : RowBound 9 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x40000408000020180000010) witnessBook_valid (by decide)
private theorem top9_6 : TopBound 9 6 7 := singleTop r9_6_0
private theorem r9_7_0 : RowBound 9 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x4020000d004000180000c00) witnessBook_valid (by decide)
private theorem top9_7 : TopBound 9 7 8 := singleTop r9_7_0
private theorem r9_8_0 : RowBound 9 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x340404c0000c110480000c0e00406018040200d0100004403) witnessBook_valid (by decide)
private theorem top9_8 : TopBound 9 8 9 := singleTop r9_8_0

theorem span9_0 : TopBound 9 0 9 := (joinTops (joinTops (joinTops top9_0 top9_1) (joinTops top9_2 top9_3)) (joinTops (joinTops top9_4 top9_5) (joinTops top9_6 (joinTops top9_7 top9_8))))
private theorem r10_0_0 : RowBound 10 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top10_0 : TopBound 10 0 1 := singleTop r10_0_0
private theorem r10_1_0 : RowBound 10 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top10_1 : TopBound 10 1 2 := singleTop r10_1_0
private theorem r10_2_0 : RowBound 10 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top10_2 : TopBound 10 2 3 := singleTop r10_2_0
private theorem r10_3_0 : RowBound 10 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top10_3 : TopBound 10 3 4 := singleTop r10_3_0
private theorem r10_4_0 : RowBound 10 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x1500014) witnessBook_valid (by decide)
private theorem top10_4 : TopBound 10 4 5 := singleTop r10_4_0
private theorem r10_5_0 : RowBound 10 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x80040000014) witnessBook_valid (by decide)
private theorem top10_5 : TopBound 10 5 6 := singleTop r10_5_0
private theorem r10_6_0 : RowBound 10 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x8000200100802008040000d) witnessBook_valid (by decide)
private theorem top10_6 : TopBound 10 6 7 := singleTop r10_6_0
private theorem r10_7_0 : RowBound 10 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x801028000000000000004060000400000) witnessBook_valid (by decide)
private theorem top10_7 : TopBound 10 7 8 := singleTop r10_7_0
private theorem r10_8_0 : RowBound 10 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x17000040101100008008060480d020000181602c0f0100e00014) witnessBook_valid (by decide)
private theorem top10_8 : TopBound 10 8 9 := singleTop r10_8_0
private theorem r10_9_0 : RowBound 10 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x140500d00014034000000000000000010080001014004000600d0000d050000000d) witnessBook_valid (by decide)
private theorem top10_9 : TopBound 10 9 10 := singleTop r10_9_0

theorem span10_0 : TopBound 10 0 10 := (joinTops (joinTops (joinTops top10_0 top10_1) (joinTops top10_2 (joinTops top10_3 top10_4))) (joinTops (joinTops top10_5 top10_6) (joinTops top10_7 (joinTops top10_8 top10_9))))
private theorem r11_0_0 : RowBound 11 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top11_0 : TopBound 11 0 1 := singleTop r11_0_0
private theorem r11_1_0 : RowBound 11 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top11_1 : TopBound 11 1 2 := singleTop r11_1_0
private theorem r11_2_0 : RowBound 11 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top11_2 : TopBound 11 2 3 := singleTop r11_2_0
private theorem r11_3_0 : RowBound 11 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top11_3 : TopBound 11 3 4 := singleTop r11_3_0
private theorem r11_4_0 : RowBound 11 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x306400) witnessBook_valid (by decide)
private theorem top11_4 : TopBound 11 4 5 := singleTop r11_4_0
private theorem r11_5_0 : RowBound 11 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x6c000040006800) witnessBook_valid (by decide)
private theorem top11_5 : TopBound 11 5 6 := singleTop r11_5_0
private theorem r11_6_0 : RowBound 11 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x74020001c00000) witnessBook_valid (by decide)
private theorem top11_6 : TopBound 11 6 7 := singleTop r11_6_0
private theorem r11_7_0 : RowBound 11 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x41e004000041f00002004010041e07800) witnessBook_valid (by decide)
private theorem top11_7 : TopBound 11 7 8 := singleTop r11_7_0
private theorem r11_8_0 : RowBound 11 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x2208401078200640007c0607800078060001e078030101c06400) witnessBook_valid (by decide)
private theorem top11_8 : TopBound 11 8 9 := singleTop r11_8_0
private theorem r11_9_0 : RowBound 11 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0xc000701e07000098000080100c000940000000000000041e0001e0900008c0007000) witnessBook_valid (by decide)
private theorem top11_9 : TopBound 11 9 10 := singleTop r11_9_0
private theorem r11_10_0 : RowBound 11 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x64290001e0641c000010000101028000000081e078000000000000064270002600000) witnessBook_valid (by decide)
private theorem top11_10 : TopBound 11 10 11 := singleTop r11_10_0

theorem span11_0 : TopBound 11 0 11 := (joinTops (joinTops (joinTops top11_0 top11_1) (joinTops top11_2 (joinTops top11_3 top11_4))) (joinTops (joinTops top11_5 (joinTops top11_6 top11_7)) (joinTops top11_8 (joinTops top11_9 top11_10))))
private theorem r12_0_0 : RowBound 12 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top12_0 : TopBound 12 0 1 := singleTop r12_0_0
private theorem r12_1_0 : RowBound 12 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top12_1 : TopBound 12 1 2 := singleTop r12_1_0
private theorem r12_2_0 : RowBound 12 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top12_2 : TopBound 12 2 3 := singleTop r12_2_0
private theorem r12_3_0 : RowBound 12 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top12_3 : TopBound 12 3 4 := singleTop r12_3_0
private theorem r12_4_0 : RowBound 12 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0xd00c19) witnessBook_valid (by decide)
private theorem top12_4 : TopBound 12 4 5 := singleTop r12_4_0
private theorem r12_5_0 : RowBound 12 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x54170040000401) witnessBook_valid (by decide)
private theorem top12_5 : TopBound 12 5 6 := singleTop r12_5_0
private theorem r12_6_0 : RowBound 12 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x20000080100c020a80200002) witnessBook_valid (by decide)
private theorem top12_6 : TopBound 12 6 7 := singleTop r12_6_0
private theorem r12_7_0 : RowBound 12 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x20010080002801000010042b0980100400) witnessBook_valid (by decide)
private theorem top12_7 : TopBound 12 7 8 := singleTop r12_7_0
private theorem r12_8_0 : RowBound 12 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x802c06004080980800c060082d01806018010100400c140b01b) witnessBook_valid (by decide)
private theorem top12_8 : TopBound 12 8 9 := singleTop r12_8_0
private theorem r12_9_0 : RowBound 12 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x5c03004040441500c0000406004000bc01018000082600401004010380d0980000c2e) witnessBook_valid (by decide)
private theorem top12_9 : TopBound 12 9 10 := singleTop r12_9_0
private theorem r12_10_0 : RowBound 12 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x3400008010500003414054020ac04034140c4020000600414000020080200802020000500105c140c00d00014) witnessBook_valid (by decide)
private theorem top12_10 : TopBound 12 10 11 := singleTop r12_10_0
private theorem r12_11_0 : RowBound 12 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x6401008000882e0500000c01000010dc03000320042a0980309836064010040100401004000d42600800098340000100c33064140c800) witnessBook_valid (by decide)
private theorem top12_11 : TopBound 12 11 12 := singleTop r12_11_0

theorem span12_0 : TopBound 12 0 12 := (joinTops (joinTops (joinTops top12_0 (joinTops top12_1 top12_2)) (joinTops top12_3 (joinTops top12_4 top12_5))) (joinTops (joinTops top12_6 (joinTops top12_7 top12_8)) (joinTops top12_9 (joinTops top12_10 top12_11))))

end CoverFive.Finite
