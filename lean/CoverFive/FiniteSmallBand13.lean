import CoverFive.FiniteBook

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem r13_0_0 : RowBound 13 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top13_0 : TopBound 13 0 1 := singleTop r13_0_0
private theorem r13_1_0 : RowBound 13 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top13_1 : TopBound 13 1 2 := singleTop r13_1_0
private theorem r13_2_0 : RowBound 13 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top13_2 : TopBound 13 2 3 := singleTop r13_2_0
private theorem r13_3_0 : RowBound 13 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top13_3 : TopBound 13 3 4 := singleTop r13_3_0
private theorem r13_4_0 : RowBound 13 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x401) witnessBook_valid (by decide)
private theorem top13_4 : TopBound 13 4 5 := singleTop r13_4_0
private theorem r13_5_0 : RowBound 13 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x5038004000502a) witnessBook_valid (by decide)
private theorem top13_5 : TopBound 13 5 6 := singleTop r13_5_0
private theorem r13_6_0 : RowBound 13 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x34000c408000020040000001) witnessBook_valid (by decide)
private theorem top13_6 : TopBound 13 6 7 := singleTop r13_6_0
private theorem r13_7_0 : RowBound 13 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x480f0000c004000040000800) witnessBook_valid (by decide)
private theorem top13_7 : TopBound 13 7 8 := singleTop r13_7_0
private theorem r13_8_0 : RowBound 13 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x180602000020060180007c0701806018060e8380040005039) witnessBook_valid (by decide)
private theorem top13_8 : TopBound 13 8 9 := singleTop r13_8_0
private theorem r13_9_0 : RowBound 13 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x340f018010203c05400018010080000c06004000043b0041207804004010040005003) witnessBook_valid (by decide)
private theorem top13_9 : TopBound 13 9 10 := singleTop r13_9_0
private theorem r13_10_0 : RowBound 13 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x50000043a004000cc0d000120180f0003e050000000000000000080080007801020000f414000380040000014) witnessBook_valid (by decide)
private theorem top13_10 : TopBound 13 10 11 := singleTop r13_10_0
private theorem r13_11_0 : RowBound 13 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0xe0020003800438000380cc000181e0f4000d00007c01078000080000000000001003f000290c4000040005000) witnessBook_valid (by decide)
private theorem top13_11 : TopBound 13 11 12 := singleTop r13_11_0
private theorem r13_12_0 : RowBound 13 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x40100401004010040102007018040501a0040003041004000040800c000080105c140bc01034380040000401) witnessBook_valid (by decide)
private theorem r13_12_10 : RowBound 13 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x42a0040010803050000040105000008140500005001) witnessBook_valid (by decide)
private theorem top13_12 : TopBound 13 12 13 := singleTop (joinRows r13_12_0 r13_12_10)

theorem span13_0 : TopBound 13 0 13 := (joinTops (joinTops (joinTops top13_0 (joinTops top13_1 top13_2)) (joinTops top13_3 (joinTops top13_4 top13_5))) (joinTops (joinTops top13_6 (joinTops top13_7 top13_8)) (joinTops (joinTops top13_9 top13_10) (joinTops top13_11 top13_12))))
private theorem r14_0_0 : RowBound 14 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top14_0 : TopBound 14 0 1 := singleTop r14_0_0
private theorem r14_1_0 : RowBound 14 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top14_1 : TopBound 14 1 2 := singleTop r14_1_0
private theorem r14_2_0 : RowBound 14 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top14_2 : TopBound 14 2 3 := singleTop r14_2_0
private theorem r14_3_0 : RowBound 14 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top14_3 : TopBound 14 3 4 := singleTop r14_3_0
private theorem r14_4_0 : RowBound 14 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x200002) witnessBook_valid (by decide)
private theorem top14_4 : TopBound 14 4 5 := singleTop r14_4_0
private theorem r14_5_0 : RowBound 14 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x20040000001) witnessBook_valid (by decide)
private theorem top14_5 : TopBound 14 5 6 := singleTop r14_5_0
private theorem r14_6_0 : RowBound 14 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x500003808070020440300014) witnessBook_valid (by decide)
private theorem top14_6 : TopBound 14 6 7 := singleTop r14_6_0
private theorem r14_7_0 : RowBound 14 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x100302c000000000000004020000100000) witnessBook_valid (by decide)
private theorem top14_7 : TopBound 14 7 8 := singleTop r14_7_0
private theorem r14_8_0 : RowBound 14 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x30000609808000060180600c06018000180610c020103200003) witnessBook_valid (by decide)
private theorem top14_8 : TopBound 14 8 9 := singleTop r14_8_0
private theorem r14_9_0 : RowBound 14 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x60180800008044000000000000000060180001806004000040f000020380000014) witnessBook_valid (by decide)
private theorem top14_9 : TopBound 14 9 10 := singleTop r14_9_0
private theorem r14_10_0 : RowBound 14 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x5000018010080005c14010060180208c0e034060000200404000080081e01045008000440100802008440000d) witnessBook_valid (by decide)
private theorem top14_10 : TopBound 14 10 11 := singleTop r14_10_0
private theorem r14_11_0 : RowBound 14 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x700110c000082e0f4000000000000000000000000c060001e09803000260000100c01000000a0261140000000000000b8020000300000) witnessBook_valid (by decide)
private theorem top14_11 : TopBound 14 11 12 := singleTop r14_11_0
private theorem r14_12_0 : RowBound 14 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x440001801038000084702803018041140200c08000040040200008044030084605400008010f4020800200002) witnessBook_valid (by decide)
private theorem r14_12_10 : RowBound 14 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x200003004320004800c020000200802008020080200802) witnessBook_valid (by decide)
private theorem top14_12 : TopBound 14 12 13 := singleTop (joinRows r14_12_0 r14_12_10)
private theorem r14_13_0 : RowBound 14 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x601845000460500000000000000000e0340000c140500011c14000020040000001) witnessBook_valid (by decide)
private theorem r14_13_9 : RowBound 14 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x200414000030500d000020040000000000000000000000000010380001011008000900102000018120040000414) witnessBook_valid (by decide)
private theorem top14_13 : TopBound 14 13 14 := singleTop (joinRows r14_13_0 r14_13_9)

theorem span14_0 : TopBound 14 0 14 := (joinTops (joinTops (joinTops top14_0 (joinTops top14_1 top14_2)) (joinTops (joinTops top14_3 top14_4) (joinTops top14_5 top14_6))) (joinTops (joinTops top14_7 (joinTops top14_8 top14_9)) (joinTops (joinTops top14_10 top14_11) (joinTops top14_12 top14_13))))
private theorem r15_0_0 : RowBound 15 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top15_0 : TopBound 15 0 1 := singleTop r15_0_0
private theorem r15_1_0 : RowBound 15 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top15_1 : TopBound 15 1 2 := singleTop r15_1_0
private theorem r15_2_0 : RowBound 15 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top15_2 : TopBound 15 2 3 := singleTop r15_2_0
private theorem r15_3_0 : RowBound 15 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top15_3 : TopBound 15 3 4 := singleTop r15_3_0
private theorem r15_4_0 : RowBound 15 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x100400) witnessBook_valid (by decide)
private theorem top15_4 : TopBound 15 4 5 := singleTop r15_4_0
private theorem r15_5_0 : RowBound 15 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x4000040000800) witnessBook_valid (by decide)
private theorem top15_5 : TopBound 15 5 6 := singleTop r15_5_0
private theorem r15_6_0 : RowBound 15 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x4020000100000) witnessBook_valid (by decide)
private theorem top15_6 : TopBound 15 6 7 := singleTop r15_6_0
private theorem r15_7_0 : RowBound 15 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x7004034000f4040000a0041f0700401000) witnessBook_valid (by decide)
private theorem top15_7 : TopBound 15 7 8 := singleTop r15_7_0
private theorem r15_8_0 : RowBound 15 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x4010040180601800128060180012806000060041f0104901000) witnessBook_valid (by decide)
private theorem top15_8 : TopBound 15 8 9 := singleTop r15_8_0
private theorem r15_9_0 : RowBound 15 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x10000284a02000010000344b01800018000000000000004020000b004000700003800) witnessBook_valid (by decide)
private theorem top15_9 : TopBound 15 9 10 := singleTop r15_9_0
private theorem r15_10_0 : RowBound 15 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x100d0004502c0f0000b0004b0180600000008010340000000000000044c0001500000) witnessBook_valid (by decide)
private theorem top15_10 : TopBound 15 10 11 := singleTop r15_10_0
private theorem r15_11_0 : RowBound 15 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0xf44a004000044f138000704a00002004460001c0104b12c011141c0104a11401010451280000445004000042a00002004010044d0f400) witnessBook_valid (by decide)
private theorem top15_11 : TopBound 15 11 12 := singleTop r15_11_0
private theorem r15_12_0 : RowBound 15 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x10060000111401000510180601804004040100802845004450c800118010080013c0100001004500f40100400) witnessBook_valid (by decide)
private theorem r15_12_10 : RowBound 15 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x1004010040100401004010040001006008000a80105000) witnessBook_valid (by decide)
private theorem top15_12 : TopBound 15 12 13 := singleTop (joinRows r15_12_0 r15_12_10)
private theorem r15_13_0 : RowBound 15 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x18000184511400010000481c010001480000000000001381400017004000040000800) witnessBook_valid (by decide)
private theorem r15_13_9 : RowBound 15 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x400004041540005c5400400004000081f07c0014c01140000080000000000000000000000034060000d004020000d) witnessBook_valid (by decide)
private theorem top15_13 : TopBound 15 13 14 := singleTop (joinRows r15_13_0 r15_13_9)
private theorem r15_14_0 : RowBound 15 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x18060004a0c8520000400004010040000007051034000000000000004020000100000) witnessBook_valid (by decide)
private theorem r15_14_9 : RowBound 15 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0x40200004010110003d00402000010001c0101c000010f4010000002c0602800008010540000000000000000000000) witnessBook_valid (by decide)
private theorem top15_14 : TopBound 15 14 15 := singleTop (joinRows r15_14_0 r15_14_9)

theorem span15_0 : TopBound 15 0 15 := (joinTops (joinTops (joinTops top15_0 (joinTops top15_1 top15_2)) (joinTops (joinTops top15_3 top15_4) (joinTops top15_5 top15_6))) (joinTops (joinTops (joinTops top15_7 top15_8) (joinTops top15_9 top15_10)) (joinTops (joinTops top15_11 top15_12) (joinTops top15_13 top15_14))))
private theorem r16_0_0 : RowBound 16 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top16_0 : TopBound 16 0 1 := singleTop r16_0_0
private theorem r16_1_0 : RowBound 16 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top16_1 : TopBound 16 1 2 := singleTop r16_1_0
private theorem r16_2_0 : RowBound 16 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top16_2 : TopBound 16 2 3 := singleTop r16_2_0
private theorem r16_3_0 : RowBound 16 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top16_3 : TopBound 16 3 4 := singleTop r16_3_0
private theorem r16_4_0 : RowBound 16 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x305417) witnessBook_valid (by decide)
private theorem top16_4 : TopBound 16 4 5 := singleTop r16_4_0
private theorem r16_5_0 : RowBound 16 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x1581f0040007c3d) witnessBook_valid (by decide)
private theorem top16_5 : TopBound 16 5 6 := singleTop r16_5_0
private theorem r16_6_0 : RowBound 16 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x4c0015c08050020200e00008) witnessBook_valid (by decide)
private theorem top16_6 : TopBound 16 6 7 := singleTop r16_6_0
private theorem r16_7_0 : RowBound 16 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x341c01c001643800058004120280f03400) witnessBook_valid (by decide)
private theorem top16_7 : TopBound 16 7 8 := singleTop r16_7_0
private theorem r16_8_0 : RowBound 16 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x14098030180602c190cc06018080f4060183d018030180601806) witnessBook_valid (by decide)
private theorem top16_8 : TopBound 16 8 9 := singleTop r16_8_0
private theorem r16_9_0 : RowBound 16 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0xc110980a01803010000340d00c000342e03000018080045a0884a01c0d02c0003c04) witnessBook_valid (by decide)
private theorem top16_9 : TopBound 16 9 10 := singleTop r16_9_0
private theorem r16_10_0 : RowBound 16 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x50000202e020000980d038080f408018061400800008018060000800808020080200016c5b020080201100014) witnessBook_valid (by decide)
private theorem top16_10 : TopBound 16 10 11 := singleTop r16_10_0
private theorem r16_11_0 : RowBound 16 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x642e0200002057174000980d0001e08c5b0003d0983d0781e018060642e078010784516c0007c451140007c1f0005b178090c85d17000) witnessBook_valid (by decide)
private theorem top16_11 : TopBound 16 11 12 := singleTop r16_11_0
private theorem r16_12_0 : RowBound 16 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0xc0d0200102c030106202c080780301806128080a00a0040c16c0802008008081846007c0100c171401417c32) witnessBook_valid (by decide)
private theorem r16_12_10 : RowBound 16 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x101983d0040807c61194640c80d0c4070081f0200d05063) witnessBook_valid (by decide)
private theorem top16_12 : TopBound 16 12 13 := singleTop (joinRows r16_12_0 r16_12_10)
private theorem r16_13_0 : RowBound 16 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x180601806018060180016c0303c000306403400014081943807c68050030040005067) witnessBook_valid (by decide)
private theorem r16_13_9 : RowBound 16 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x1581400406030081b4030506c004000e0061ac0007c6a0e0001a41c01800020450200007014018030181e0041200c04) witnessBook_valid (by decide)
private theorem top16_13 : TopBound 16 13 14 := singleTop (joinRows r16_13_0 r16_13_9)
private theorem r16_14_0 : RowBound 16 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0xc060180601803018260000400c0f0005d0501c0380815c001746e1a4020540300014) witnessBook_valid (by decide)
private theorem r16_14_9 : RowBound 16 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0xc0004412018000385d0500000c1407c0203c03034080141500c0207c640000606c5b0001f07c5d0000c0180602045008090440d018000184501c000480f) witnessBook_valid (by decide)
private theorem top16_14 : TopBound 16 14 15 := singleTop (joinRows r16_14_0 r16_14_9)
private theorem r16_15_0 : RowBound 16 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0xd0f47001012028001bc14034000c86c0004a0041f0c81405400) witnessBook_valid (by decide)
private theorem r16_15_8 : RowBound 16 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0x150f40800006010140003219c140001707c000340604800170730500005c010200b0180a020321400105c32020720f44a16c5b004711b84a000080200800008020080000a0340016c5b01c0002c04140191280601806) witnessBook_valid (by decide)
private theorem top16_15 : TopBound 16 15 16 := singleTop (joinRows r16_15_0 r16_15_8)

theorem span16_0 : TopBound 16 0 16 := (joinTops (joinTops (joinTops (joinTops top16_0 top16_1) (joinTops top16_2 top16_3)) (joinTops (joinTops top16_4 top16_5) (joinTops top16_6 top16_7))) (joinTops (joinTops (joinTops top16_8 top16_9) (joinTops top16_10 top16_11)) (joinTops (joinTops top16_12 top16_13) (joinTops top16_14 top16_15))))
private theorem r17_0_0 : RowBound 17 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top17_0 : TopBound 17 0 1 := singleTop r17_0_0
private theorem r17_1_0 : RowBound 17 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top17_1 : TopBound 17 1 2 := singleTop r17_1_0
private theorem r17_2_0 : RowBound 17 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top17_2 : TopBound 17 2 3 := singleTop r17_2_0
private theorem r17_3_0 : RowBound 17 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top17_3 : TopBound 17 3 4 := singleTop r17_3_0
private theorem r17_4_0 : RowBound 17 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0xc0d) witnessBook_valid (by decide)
private theorem top17_4 : TopBound 17 4 5 := singleTop r17_4_0
private theorem r17_5_0 : RowBound 17 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x4010040002008) witnessBook_valid (by decide)
private theorem top17_5 : TopBound 17 5 6 := singleTop r17_5_0
private theorem r17_6_0 : RowBound 17 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x40000408000020e00000040) witnessBook_valid (by decide)
private theorem top17_6 : TopBound 17 6 7 := singleTop r17_6_0
private theorem r17_7_0 : RowBound 17 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x40200008004000200002000) witnessBook_valid (by decide)
private theorem top17_7 : TopBound 17 7 8 := singleTop r17_7_0
private theorem r17_8_0 : RowBound 17 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x5004018000207500c001d05300406018080180600c0001807) witnessBook_valid (by decide)
private theorem top17_8 : TopBound 17 8 9 := singleTop r17_8_0
private theorem r17_9_0 : RowBound 17 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x5003044120180f00c000340f01800020200e00012c3d0040601808018060180000c50) witnessBook_valid (by decide)
private theorem top17_9 : TopBound 17 9 10 := singleTop r17_9_0
private theorem r17_10_0 : RowBound 17 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x50001780801c0001014000530200d0001203400000000000000001008001287600400020080000d030000000d) witnessBook_valid (by decide)
private theorem top17_10 : TopBound 17 10 11 := singleTop r17_10_0
private theorem r17_11_0 : RowBound 17 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0xc4c0001e16c030003d1b40007803018001e0000080107800020000000000000004770000800c000240006400) witnessBook_valid (by decide)
private theorem top17_11 : TopBound 17 11 12 := singleTop r17_11_0
private theorem r17_12_0 : RowBound 17 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x380807801018061e83d0201e004060180706c000040800400020010e0000085b00401004010440d1e40017419) witnessBook_valid (by decide)
private theorem r17_12_10 : RowBound 17 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x1d42400400004331ec00064140340000801030000343e) witnessBook_valid (by decide)
private theorem top17_12 : TopBound 17 12 13 := singleTop (joinRows r17_12_0 r17_12_10)
private theorem r17_13_0 : RowBound 17 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x305b018010185b01c0001c01008000203100400004050040e1dc08004010040005052) witnessBook_valid (by decide)
private theorem r17_13_9 : RowBound 17 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x401004010040100401004010040000c38008000e0010e0000e0040480000408004001400d03c0d00c060040612803) witnessBook_valid (by decide)
private theorem top17_13 : TopBound 17 13 14 := singleTop (joinRows r17_13_0 r17_13_9)
private theorem r17_14_0 : RowBound 17 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x3018060000600c0000000000000007c0e0001dc5d0040000408000020440000014) witnessBook_valid (by decide)
private theorem r17_14_9 : RowBound 17 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0x400004060180000c0e004000040300002018060007700411000021740000000000000000000000000060180007801008000104101800018060180001806) witnessBook_valid (by decide)
private theorem top17_14 : TopBound 17 14 15 := singleTop (joinRows r17_14_0 r17_14_9)
private theorem r17_15_0 : RowBound 17 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0x3450010000200000000000000040200008004001f40004400) witnessBook_valid (by decide)
private theorem r17_15_8 : RowBound 17 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0x10080001806034000340100800034010000601808000011dc010007f0007412c4a000020047700035000000000000000000000001203c000305b01800018040007e1280600006) witnessBook_valid (by decide)
private theorem top17_15 : TopBound 17 15 16 := singleTop (joinRows r17_15_0 r17_15_8)
private theorem r17_16_0 : RowBound 17 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0xfc0d0ec00020190e0000b4080045d2000800c0d0200002008) witnessBook_valid (by decide)
private theorem r17_16_8 : RowBound 17 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0xd0203c0000c1400d00019148140000800c08000080180300019174140000e020010e00800c0601c0521001038830200802008020080200102008020080004c0f4820005b0245d000080200800008020080000802003034810880c00c06020140f43d00c0601808) witnessBook_valid (by decide)
private theorem top17_16 : TopBound 17 16 17 := singleTop (joinRows r17_16_0 r17_16_8)

theorem span17_0 : TopBound 17 0 17 := (joinTops (joinTops (joinTops (joinTops top17_0 top17_1) (joinTops top17_2 top17_3)) (joinTops (joinTops top17_4 top17_5) (joinTops top17_6 top17_7))) (joinTops (joinTops (joinTops top17_8 top17_9) (joinTops top17_10 top17_11)) (joinTops (joinTops top17_12 top17_13) (joinTops top17_14 (joinTops top17_15 top17_16)))))
private theorem r18_0_0 : RowBound 18 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top18_0 : TopBound 18 0 1 := singleTop r18_0_0
private theorem r18_1_0 : RowBound 18 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top18_1 : TopBound 18 1 2 := singleTop r18_1_0
private theorem r18_2_0 : RowBound 18 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top18_2 : TopBound 18 2 3 := singleTop r18_2_0
private theorem r18_3_0 : RowBound 18 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top18_3 : TopBound 18 3 4 := singleTop r18_3_0
private theorem r18_4_0 : RowBound 18 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x400003) witnessBook_valid (by decide)
private theorem top18_4 : TopBound 18 4 5 := singleTop r18_4_0
private theorem r18_5_0 : RowBound 18 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x12004000000c) witnessBook_valid (by decide)
private theorem top18_5 : TopBound 18 5 6 := singleTop r18_5_0
private theorem r18_6_0 : RowBound 18 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x80001c01008020080b00008) witnessBook_valid (by decide)
private theorem top18_6 : TopBound 18 6 7 := singleTop r18_6_0
private theorem r18_7_0 : RowBound 18 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x8011b8000000000000004800003500000) witnessBook_valid (by decide)
private theorem top18_7 : TopBound 18 7 8 := singleTop r18_7_0
private theorem r18_8_0 : RowBound 18 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x520000421464000140080603008010000180b018060180800008) witnessBook_valid (by decide)
private theorem top18_8 : TopBound 18 8 9 := singleTop r18_8_0
private theorem r18_9_0 : RowBound 18 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x14034040000d05c000000000000000010080000c08004000180d000060180000003) witnessBook_valid (by decide)
private theorem top18_9 : TopBound 18 9 10 := singleTop r18_9_0
private theorem r18_10_0 : RowBound 18 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x34000540d09800034140981703804010110542600026010260000800806028080200001807018060180400014) witnessBook_valid (by decide)
private theorem top18_10 : TopBound 18 10 11 := singleTop r18_10_0
private theorem r18_11_0 : RowBound 18 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x981e078000980409800000000000000000000000781e0000412c8700001000010781e0000000865218000000000000010030001c00000) witnessBook_valid (by decide)
private theorem top18_11 : TopBound 18 11 12 := singleTop r18_11_0
private theorem r18_12_0 : RowBound 18 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x5c000080101800034030780202c060280822402000260045b00002008020080202800030010108800c0d0005d) witnessBook_valid (by decide)
private theorem r18_12_10 : RowBound 18 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x520002600402000031948b000140541e00807018040508a) witnessBook_valid (by decide)
private theorem top18_12 : TopBound 18 12 13 := singleTop (joinRows r18_12_0 r18_12_10)
private theorem r18_13_0 : RowBound 18 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0xc018060005b02000000000000000007008001dc01048000e00c00038004000005d) witnessBook_valid (by decide)
private theorem r18_13_9 : RowBound 18 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x1400408000020308c0005d00400000000000000000000000000d0440002806018000f4140340000406004000340d) witnessBook_valid (by decide)
private theorem top18_13 : TopBound 18 13 14 := singleTop (joinRows r18_13_0 r18_13_9)
private theorem r18_14_0 : RowBound 18 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x98060180216c080280300002004770008e0085100c080080003c01008020088d00003) witnessBook_valid (by decide)
private theorem r18_14_9 : RowBound 18 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0x800010010200002c0f008001380100802008020080200802008020080400026004260000207003000040100401806008040100409800018010080003412) witnessBook_valid (by decide)
private theorem top18_14 : TopBound 18 14 15 := singleTop (joinRows r18_14_0 r18_14_9)
private theorem r18_15_0 : RowBound 18 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0x650001c0108f00000008010340000000000000041c0000400000) witnessBook_valid (by decide)
private theorem r18_15_8 : RowBound 18 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0x20040600006010040000200404000000000000000000000000000000000010180001865008001440114800240000101e0040000404070000000412c0b0005b018060000000000000000000000004010000100601800) witnessBook_valid (by decide)
private theorem top18_15 : TopBound 18 15 16 := singleTop (joinRows r18_15_0 r18_15_8)
private theorem r18_16_0 : RowBound 18 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0x8b000030705d0005d0085201c081380017491010030280f0000c) witnessBook_valid (by decide)
private theorem r18_16_8 : RowBound 18 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0x10000282d020000101c03400250040480003c021fc060180600c930e002070030340c0000601806000070e0120005d0306e01c0302c920087700c0d0305215c000981e16c001dc8f174000340e21c0816c080180601c0d0000d0340d00003034260503d010060180b) witnessBook_valid (by decide)
private theorem top18_16 : TopBound 18 16 17 := singleTop (joinRows r18_16_0 r18_16_8)
private theorem r18_17_0 : RowBound 18 17 0 7 :=
  rowBound_of_block (width := 10) (data := 0x100800148080040001c080000d00c0000008) witnessBook_valid (by decide)
private theorem r18_17_7 : RowBound 18 17 7 14 :=
  rowBound_of_block (width := 10) (data := 0x10000a0340c0000101c0100091020000200802000008010200002008000000000000000000000000005417000960200b0000a02014000030340f0000d00c00254140100003008000000000000000) witnessBook_valid (by decide)
private theorem r18_17_14 : RowBound 18 17 14 17 :=
  rowBound_of_block (width := 10) (data := 0x301c080000800c140005d1740300007020000000000000000000000000000000000000100800018060180000c010080002c03) witnessBook_valid (by decide)
private theorem top18_17 : TopBound 18 17 18 := singleTop (joinRows r18_17_0 (joinRows r18_17_7 r18_17_14))

theorem span18_0 : TopBound 18 0 18 := (joinTops (joinTops (joinTops (joinTops top18_0 top18_1) (joinTops top18_2 top18_3)) (joinTops (joinTops top18_4 top18_5) (joinTops top18_6 (joinTops top18_7 top18_8)))) (joinTops (joinTops (joinTops top18_9 top18_10) (joinTops top18_11 top18_12)) (joinTops (joinTops top18_13 top18_14) (joinTops top18_15 (joinTops top18_16 top18_17)))))

end CoverFive.Finite
