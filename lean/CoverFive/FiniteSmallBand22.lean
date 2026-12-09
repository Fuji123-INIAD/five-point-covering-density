import CoverFive.FiniteBook

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem r22_0_0 : RowBound 22 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top22_0 : TopBound 22 0 1 := singleTop r22_0_0
private theorem r22_1_0 : RowBound 22 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top22_1 : TopBound 22 1 2 := singleTop r22_1_0
private theorem r22_2_0 : RowBound 22 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top22_2 : TopBound 22 2 3 := singleTop r22_2_0
private theorem r22_3_0 : RowBound 22 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top22_3 : TopBound 22 3 4 := singleTop r22_3_0
private theorem r22_4_0 : RowBound 22 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x200002) witnessBook_valid (by decide)
private theorem top22_4 : TopBound 22 4 5 := singleTop r22_4_0
private theorem r22_5_0 : RowBound 22 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x20040000001) witnessBook_valid (by decide)
private theorem top22_5 : TopBound 22 5 6 := singleTop r22_5_0
private theorem r22_6_0 : RowBound 22 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x174000f80800c021b89b0005d) witnessBook_valid (by decide)
private theorem top22_6 : TopBound 22 6 7 := singleTop r22_6_0
private theorem r22_7_0 : RowBound 22 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x1484b07c000000000000004020000100000) witnessBook_valid (by decide)
private theorem top22_7 : TopBound 22 7 8 := singleTop r22_7_0
private theorem r22_8_0 : RowBound 22 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x8b0000410cd50005d00c0607c260f400018431d00200c6400026) witnessBook_valid (by decide)
private theorem top22_8 : TopBound 22 8 9 := singleTop r22_8_0
private theorem r22_9_0 : RowBound 22 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x30e41b000d600c0000000000000005c170001485d00400004d70000207000000d6) witnessBook_valid (by decide)
private theorem top22_9 : TopBound 22 9 10 := singleTop r22_9_0
private theorem r22_10_0 : RowBound 22 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x5000170010080008c141204210c0209828098500000200450000080082608c26008000a801008020081900014) witnessBook_valid (by decide)
private theorem top22_10 : TopBound 22 10 11 := singleTop r22_10_0
private theorem r22_11_0 : RowBound 22 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0xf40106800008190a000000000000000000000000f422000030781c0001f0000107801000000781e07800000000000000c020001e00000) witnessBook_valid (by decide)
private theorem top22_11 : TopBound 22 11 12 := singleTop r22_11_0
private theorem r22_12_0 : RowBound 22 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0xb80017401078000089d10cd910c040780209808000d8004020000814826008260980000801098020980200002) witnessBook_valid (by decide)
private theorem r22_12_10 : RowBound 22 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x20002e0042e0001e078020000200802008020080200802) witnessBook_valid (by decide)
private theorem top22_12 : TopBound 22 12 13 := singleTop (joinRows r22_12_0 r22_12_10)
private theorem r22_13_0 : RowBound 22 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0xdc01874000db0980000000000000009900c001485d368000fc88000020040000001) witnessBook_valid (by decide)
private theorem r22_13_9 : RowBound 22 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x2004570005d0a02e0000200400000000000000000000000000137c003789d008002c4013180000cdd0040000403) witnessBook_valid (by decide)
private theorem top22_13 : TopBound 22 13 14 := singleTop (joinRows r22_13_0 r22_13_9)
private theorem r22_14_0 : RowBound 22 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x98030182610c2600c26000043881f00026098030984315c00384e026002070ad00014) witnessBook_valid (by decide)
private theorem r22_14_9 : RowBound 22 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0x50000b8c60980000c9d07000108030f40237c431142608c26134020e42e0000307c260001e00c3d0006410c0410c450081e098820980001845114000a09d) witnessBook_valid (by decide)
private theorem top22_14 : TopBound 22 14 15 := singleTop (joinRows r22_14_0 r22_14_9)
private theorem r22_15_0 : RowBound 22 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0x4b0004b0101f000001b89b034000000000000004020000100000) witnessBook_valid (by decide)
private theorem r22_15_8 : RowBound 22 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0x440f44300026010260004e19ce30000000000000000000000000000000000100800010452d00018801008000040007c1f114000041e0040000045114450000200492000000000000000000000000412c00128b407c00) witnessBook_valid (by decide)
private theorem top22_15 : TopBound 22 15 16 := singleTop (joinRows r22_15_0 r22_15_8)
private theorem r22_16_0 : RowBound 22 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0x5c000e612c4b0005d1485c07c083940007ce400c021485d0001c) witnessBook_valid (by decide)
private theorem r22_16_8 : RowBound 22 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0x22c001401f020000984b170001485007c0000c3906ce93700312c260f46900c1f0705c0005d00c060005d170030001c148290087010c4502028098e8008500b8000984507c000781e1b800174262d00816c022d02639c030005d25c61000d6070260982600c0601826) witnessBook_valid (by decide)
private theorem top22_16 : TopBound 22 16 17 := singleTop (joinRows r22_16_0 r22_16_8)
private theorem r22_17_0 : RowBound 22 17 0 7 :=
  rowBound_of_block (width := 10) (data := 0x3e0e00007c5d0040000408000022f000000d6) witnessBook_valid (by decide)
private theorem r22_17_7 : RowBound 22 17 7 14 :=
  rowBound_of_block (width := 10) (data := 0x10000137445000990fc01000013a8000089d1140016c012e800008c5000000000000000000000000008c280002300402000500989d0005c0f83f00093370000f43d0c40012c26000000000000000) witnessBook_valid (by decide)
private theorem r22_17_14 : RowBound 22 17 14 17 :=
  rowBound_of_block (width := 10) (data := 0x5d170080000825c260005d0fced000d6020000000000000000000000000000000000004210c0010c06018000983d3b0003ac43) witnessBook_valid (by decide)
private theorem top22_17 : TopBound 22 17 18 := singleTop (joinRows r22_17_0 (joinRows r22_17_7 r22_17_14))
private theorem r22_18_0 : RowBound 22 18 0 7 :=
  rowBound_of_block (width := 10) (data := 0xed008c514808008000e00100802008ee0005d) witnessBook_valid (by decide)
private theorem r22_18_7 : RowBound 22 18 7 14 :=
  rowBound_of_block (width := 10) (data := 0x20001e00445000610f802000290040200802008020080200802008020780007801078000081e078000b8261c0262b802010263c41c00003004020000d00c4e1b0f00084b1902614800008013bc00) witnessBook_valid (by decide)
private theorem r22_18_14 : RowBound 22 18 14 18 :=
  rowBound_of_block (width := 10) (data := 0x174000f40100800098f7190003d801008003d40814803170020785200c261b8520e0023d05d1480400002004f30000412c7000002004520002200803010740984a00c33008983c803) witnessBook_valid (by decide)
private theorem top22_18 : TopBound 22 18 19 := singleTop (joinRows r22_18_0 (joinRows r22_18_7 r22_18_14))
private theorem r22_19_0 : RowBound 22 19 0 6 :=
  rowBound_of_block (width := 10) (data := 0x12c020001900000) witnessBook_valid (by decide)
private theorem r22_19_6 : RowBound 22 19 6 12 :=
  rowBound_of_block (width := 10) (data := 0x1e000030781e0001e00c1e00000150013e0000082621c000000000000000000000019c03000982a031000500000128401000003d0030e000) witnessBook_valid (by decide)
private theorem r22_19_12 : RowBound 22 19 12 18 :=
  rowBound_of_block (width := 10) (data := 0x4b018000981e0980000c9b17000314030180010c000041e004003880412c00004a100400000260781e000432d0060004b28cf90000000000000000000000000000000001900800078012d0000102600800) witnessBook_valid (by decide)
private theorem r22_19_18 : RowBound 22 19 18 19 :=
  rowBound_of_block (width := 10) (data := 0xc011d00000803098002600100c000084b3bc00) witnessBook_valid (by decide)
private theorem top22_19 : TopBound 22 19 20 := singleTop (joinRows (joinRows r22_19_0 r22_19_6) (joinRows r22_19_12 r22_19_18))
private theorem r22_20_0 : RowBound 22 20 0 6 :=
  rowBound_of_block (width := 10) (data := 0x3e800008013bc021640200002) witnessBook_valid (by decide)
private theorem r22_20_6 : RowBound 22 20 6 12 :=
  rowBound_of_block (width := 10) (data := 0x20003d0046e0001e0780200002008020080200802008020e4000700106800008ee38c1f3f4fc3ec020981f0005200402000d6174060085d) witnessBook_valid (by decide)
private theorem r22_20_12 : RowBound 22 20 12 18 :=
  rowBound_of_block (width := 10) (data := 0x3f000060042a000020f9000001f00438000020fc1f07c520a01e008520980d07c1f148380089b35400140010080007c1f12c003bc010080035823070023fc2607c0612c570cc023f8280000200423000d62200d0000200423008b109886098500988700819) witnessBook_valid (by decide)
private theorem r22_20_18 : RowBound 22 20 18 20 :=
  rowBound_of_block (width := 10) (data := 0x20009b004570001907802000ad0045d000ee06402000020080200802008020080200802008020080200802) witnessBook_valid (by decide)
private theorem top22_20 : TopBound 22 20 21 := singleTop (joinRows (joinRows r22_20_0 r22_20_6) (joinRows r22_20_12 r22_20_18))
private theorem r22_21_0 : RowBound 22 21 0 6 :=
  rowBound_of_block (width := 10) (data := 0x20000f85d000020040000001) witnessBook_valid (by decide)
private theorem r22_21_6 : RowBound 22 21 6 12 :=
  rowBound_of_block (width := 10) (data := 0x110800140c5008000640100c001490100400004140001c10c03000fe098000000000000000081480026c1c) witnessBook_valid (by decide)
private theorem r22_21_12 : RowBound 22 21 12 18 :=
  rowBound_of_block (width := 10) (data := 0x80004335c010000124d04000e40200100001174000985d098000985d10c000205d020001741c0000000000000000000000000000000000000c260002609803000260982600026098140009d00c9d0001c37003000ee05000008011d80040c264080000801) witnessBook_valid (by decide)
private theorem r22_21_18 : RowBound 22 21 18 21 :=
  rowBound_of_block (width := 10) (data := 0x20045d000263581400002004140001c3585d00002004000000000000000000000000000000000000000000000011b80000c1c008000980107000148bc0080019801) witnessBook_valid (by decide)
private theorem top22_21 : TopBound 22 21 22 := singleTop (joinRows (joinRows r22_21_0 r22_21_6) (joinRows r22_21_12 r22_21_18))

theorem span22_0 : TopBound 22 0 22 := (joinTops (joinTops (joinTops (joinTops top22_0 top22_1) (joinTops top22_2 (joinTops top22_3 top22_4))) (joinTops (joinTops top22_5 (joinTops top22_6 top22_7)) (joinTops top22_8 (joinTops top22_9 top22_10)))) (joinTops (joinTops (joinTops top22_11 top22_12) (joinTops top22_13 (joinTops top22_14 top22_15))) (joinTops (joinTops top22_16 (joinTops top22_17 top22_18)) (joinTops top22_19 (joinTops top22_20 top22_21)))))
private theorem r23_0_0 : RowBound 23 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top23_0 : TopBound 23 0 1 := singleTop r23_0_0
private theorem r23_1_0 : RowBound 23 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top23_1 : TopBound 23 1 2 := singleTop r23_1_0
private theorem r23_2_0 : RowBound 23 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top23_2 : TopBound 23 2 3 := singleTop r23_2_0
private theorem r23_3_0 : RowBound 23 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top23_3 : TopBound 23 3 4 := singleTop r23_3_0
private theorem r23_4_0 : RowBound 23 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x100400) witnessBook_valid (by decide)
private theorem top23_4 : TopBound 23 4 5 := singleTop r23_4_0
private theorem r23_5_0 : RowBound 23 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x4000040000800) witnessBook_valid (by decide)
private theorem top23_5 : TopBound 23 5 6 := singleTop r23_5_0
private theorem r23_6_0 : RowBound 23 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x4020000100000) witnessBook_valid (by decide)
private theorem top23_6 : TopBound 23 6 7 := singleTop r23_6_0
private theorem r23_7_0 : RowBound 23 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0xc08020000280d000260043100c0d07c00) witnessBook_valid (by decide)
private theorem top23_7 : TopBound 23 7 8 := singleTop r23_7_0
private theorem r23_8_0 : RowBound 23 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x802c0602808098000180601c0001806000e6004040101407400) witnessBook_valid (by decide)
private theorem top23_8 : TopBound 23 8 9 := singleTop r23_8_0
private theorem r23_9_0 : RowBound 23 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x5c00010040440009800034060480000c0000000000000040200026004000980009800) witnessBook_valid (by decide)
private theorem top23_9 : TopBound 23 9 10 := singleTop r23_9_0
private theorem r23_10_0 : RowBound 23 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x540d00004034140000800006010140000000801034000000000000004140000d00000) witnessBook_valid (by decide)
private theorem top23_10 : TopBound 23 10 11 := singleTop r23_10_0
private theorem r23_11_0 : RowBound 23 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x414940040000426050000f4030000200424000260c877314010f446274081dc0107ce4098000041e004000041e00002004010041409800) witnessBook_valid (by decide)
private theorem top23_11 : TopBound 23 11 12 := singleTop r23_11_0
private theorem r23_12_0 : RowBound 23 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x1289f0000107801000031284a128040044a128080981e0041f07c0000c010080007801000010041e00c0100400) witnessBook_valid (by decide)
private theorem r23_12_10 : RowBound 23 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x100401004010040100401004001281f008000780105000) witnessBook_valid (by decide)
private theorem top23_12 : TopBound 23 12 13 := singleTop (joinRows r23_12_0 r23_12_10)
private theorem r23_13_0 : RowBound 23 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x2000018040500010c00031060340009800000000000005c1400026004000040000800) witnessBook_valid (by decide)
private theorem r23_13_9 : RowBound 23 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x4000044315c000981e00400004000087b0cc003d0010500000800000000000000000000000540d000040040200026) witnessBook_valid (by decide)
private theorem top23_13 : TopBound 23 13 14 := singleTop (joinRows r23_13_0 r23_13_9)
private theorem r23_14_0 : RowBound 23 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x2806000040701400003000040980d000000441c00c000000000000004020000100000) witnessBook_valid (by decide)
private theorem r23_14_9 : RowBound 23 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0x40200045098030001e00402000010004500c450000109801000000340411400008010340000000000000000000000) witnessBook_valid (by decide)
private theorem top23_14 : TopBound 23 14 15 := singleTop (joinRows r23_14_0 r23_14_9)
private theorem r23_15_0 : RowBound 23 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0x802851010770980041c1103400244150004a0045110c0d38c00) witnessBook_valid (by decide)
private theorem r23_15_8 : RowBound 23 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0x3d1281700004010110005142c0d0010512800034044280005d09034001c8011f0450104527508078010c83d10c45010451144a0044a12843000040180c0004305c14000040180002c460380009806018060100401004) witnessBook_valid (by decide)
private theorem top23_15 : TopBound 23 15 16 := singleTop (joinRows r23_15_0 r23_15_8)
private theorem r23_16_0 : RowBound 23 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0x8098030340c0980002008020002683c00040004034301407c00) witnessBook_valid (by decide)
private theorem r23_16_8 : RowBound 23 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0x54170c84a0200b0180a020910c81505c8b0000327c0d0000600c0800015108030008d07c0001006030000981705000398010c403114260201e00c0106c1f19026114260201e0041f4348b0010a01c0800008034140000400c000980b03c000980b0203d0180601850) witnessBook_valid (by decide)
private theorem top23_16 : TopBound 23 16 17 := singleTop (joinRows r23_16_0 r23_16_8)
private theorem r23_17_0 : RowBound 23 17 0 7 :=
  rowBound_of_block (width := 10) (data := 0x402000080040000c0017400) witnessBook_valid (by decide)
private theorem r23_17_7 : RowBound 23 17 7 14 :=
  rowBound_of_block (width := 10) (data := 0x100800114070200002001008000e40100045114080000110c010001b0000327408000020043200052000000000000000000000000e02000020060180000c0800008018060010e000080200800008) witnessBook_valid (by decide)
private theorem r23_17_14 : RowBound 23 17 14 17 :=
  rowBound_of_block (width := 10) (data := 0x2000020080200000c0802000020030200002000034771280001806020000207d044003b400000000000000000000000000000000) witnessBook_valid (by decide)
private theorem top23_17 : TopBound 23 17 18 := singleTop (joinRows r23_17_0 (joinRows r23_17_7 r23_17_14))
private theorem r23_18_0 : RowBound 23 18 0 7 :=
  rowBound_of_block (width := 10) (data := 0x801020000000000000004050000d00000) witnessBook_valid (by decide)
private theorem r23_18_7 : RowBound 23 18 7 14 :=
  rowBound_of_block (width := 10) (data := 0x13d0001281e0080007801220000980043c1e004000044a1b800000150980800006010140000000000000000000000091020000180a02000020002642d19000) witnessBook_valid (by decide)
private theorem r23_18_14 : RowBound 23 18 14 18 :=
  rowBound_of_block (width := 10) (data := 0x280d00077098070000b098080000a0340c00004000c512806000060f40800047010d100000008010100002826020000080103400) witnessBook_valid (by decide)
private theorem top23_18 : TopBound 23 18 19 := singleTop (joinRows r23_18_0 (joinRows r23_18_7 r23_18_14))
private theorem r23_19_0 : RowBound 23 19 0 6 :=
  rowBound_of_block (width := 10) (data := 0x40600002004010041444000) witnessBook_valid (by decide)
private theorem r23_19_6 : RowBound 23 19 6 12 :=
  rowBound_of_block (width := 10) (data := 0x1e0781e00c4307801078030780044c15004000040d05000144170000200411000260c88311c01449110f00302c010280800c000040600400) witnessBook_valid (by decide)
private theorem r23_19_12 : RowBound 23 19 12 18 :=
  rowBound_of_block (width := 10) (data := 0x3018000080100c000391502000008010180000c06018060041e4500414403020970040600cbc01004004040100401006018060040401004000010780100046028060000106801000010780000843020000180105000008010040100401004010040100401) witnessBook_valid (by decide)
private theorem r23_19_18 : RowBound 23 19 18 19 :=
  rowBound_of_block (width := 10) (data := 0x2c06004000041e054002449a004000040a02000) witnessBook_valid (by decide)
private theorem top23_19 : TopBound 23 19 20 := singleTop (joinRows (joinRows r23_19_0 r23_19_6) (joinRows r23_19_12 r23_19_18))
private theorem r23_20_0 : RowBound 23 20 0 6 :=
  rowBound_of_block (width := 10) (data := 0x2c01000010040d2680100400) witnessBook_valid (by decide)
private theorem r23_20_6 : RowBound 23 20 6 12 :=
  rowBound_of_block (width := 10) (data := 0x100401004010040100401004000341400800050010340045839000010a4010002605c0e010040041538c08034060040d098000180100800) witnessBook_valid (by decide)
private theorem r23_20_12 : RowBound 23 20 12 18 :=
  rowBound_of_block (width := 10) (data := 0x8018000041e004000700e0200000406004004140b03c0407c01034260100d0203502c010110c0380d0f4010501c010060180b4480103443000200040200011048060000e00402000260040000415034000100d0040000401050261281f0c84a078010781e) witnessBook_valid (by decide)
private theorem r23_20_18 : RowBound 23 20 18 20 :=
  rowBound_of_block (width := 10) (data := 0x10040100401004010040100401004010040100401004000340600800078010500005c40008000180103400) witnessBook_valid (by decide)
private theorem top23_20 : TopBound 23 20 21 := singleTop (joinRows (joinRows r23_20_0 r23_20_6) (joinRows r23_20_12 r23_20_18))
private theorem r23_21_0 : RowBound 23 21 0 6 :=
  rowBound_of_block (width := 10) (data := 0x200d00057004000040000800) witnessBook_valid (by decide)
private theorem r23_21_6 : RowBound 23 21 6 12 :=
  rowBound_of_block (width := 10) (data := 0x8320880024c01078000080000000000000000000000034030000d00402000140540031004034001480001c030100007c000000000000) witnessBook_valid (by decide)
private theorem r23_21_12 : RowBound 23 21 12 18 :=
  rowBound_of_block (width := 10) (data := 0x803000034010080000c0d02000020010080014808000143901f0000d1dc07000570200d0001f000141184a000140100600008460170001c0000000000000000000000000000000001405000034140500005014034000500100001129170006e00c0100001) witnessBook_valid (by decide)
private theorem r23_21_18 : RowBound 23 21 18 21 :=
  rowBound_of_block (width := 10) (data := 0x4000040d0500003414004000040d05000034140040000400008330100005001078000085100c000240103400008000000000000000000000000000000000000000000) witnessBook_valid (by decide)
private theorem top23_21 : TopBound 23 21 22 := singleTop (joinRows (joinRows r23_21_0 r23_21_6) (joinRows r23_21_12 r23_21_18))
private theorem r23_22_0 : RowBound 23 22 0 5 :=
  rowBound_of_block (width := 10) (data := 0x4020000100000) witnessBook_valid (by decide)
private theorem r23_22_5 : RowBound 23 22 5 10 :=
  rowBound_of_block (width := 10) (data := 0x22ced0000410c1c00008000bc4301f0000000d05148000000000000) witnessBook_valid (by decide)
private theorem r23_22_10 : RowBound 23 22 10 15 :=
  rowBound_of_block (width := 10) (data := 0x9803098000982600c000982605000000000000000000000000000000000004020004322c520001e00402000010003d07c2200001078010000016070108000080105000) witnessBook_valid (by decide)
private theorem r23_22_15 : RowBound 23 22 15 20 :=
  rowBound_of_block (width := 10) (data := 0x40000c0409800004030040010d0c00c000049a00400000263982600002004260004a0f008000020046400000000000000000000000000000000000000000002600c000981f09800098260200000c2607c00098002744a10c000105046400100e314800) witnessBook_valid (by decide)
private theorem r23_22_20 : RowBound 23 22 20 22 :=
  rowBound_of_block (width := 10) (data := 0x10080007c2109800098010080038c1f174004680100800) witnessBook_valid (by decide)
private theorem top23_22 : TopBound 23 22 23 := singleTop (joinRows (joinRows r23_22_0 r23_22_5) (joinRows r23_22_10 (joinRows r23_22_15 r23_22_20)))

theorem span23_0 : TopBound 23 0 23 := (joinTops (joinTops (joinTops (joinTops top23_0 top23_1) (joinTops top23_2 (joinTops top23_3 top23_4))) (joinTops (joinTops top23_5 (joinTops top23_6 top23_7)) (joinTops top23_8 (joinTops top23_9 top23_10)))) (joinTops (joinTops (joinTops top23_11 (joinTops top23_12 top23_13)) (joinTops top23_14 (joinTops top23_15 top23_16))) (joinTops (joinTops top23_17 (joinTops top23_18 top23_19)) (joinTops top23_20 (joinTops top23_21 top23_22)))))
private theorem r24_0_0 : RowBound 24 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top24_0 : TopBound 24 0 1 := singleTop r24_0_0
private theorem r24_1_0 : RowBound 24 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top24_1 : TopBound 24 1 2 := singleTop r24_1_0
private theorem r24_2_0 : RowBound 24 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top24_2 : TopBound 24 2 3 := singleTop r24_2_0
private theorem r24_3_0 : RowBound 24 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top24_3 : TopBound 24 3 4 := singleTop r24_3_0
private theorem r24_4_0 : RowBound 24 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0xd603442) witnessBook_valid (by decide)
private theorem top24_4 : TopBound 24 4 5 := singleTop r24_4_0
private theorem r24_5_0 : RowBound 24 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x50290040005022) witnessBook_valid (by decide)
private theorem top24_5 : TopBound 24 5 6 := singleTop r24_5_0
private theorem r24_6_0 : RowBound 24 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x3400260080340203403000e6) witnessBook_valid (by decide)
private theorem top24_6 : TopBound 24 6 7 := singleTop r24_6_0
private theorem r24_7_0 : RowBound 24 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x340346c000480f0000c0041f38c7700c00) witnessBook_valid (by decide)
private theorem top24_7 : TopBound 24 7 8 := singleTop r24_7_0
private theorem r24_8_0 : RowBound 24 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x3018060205000c060180600c0701806018060f41f0105d05003) witnessBook_valid (by decide)
private theorem top24_8 : TopBound 24 8 9 := singleTop r24_8_0
private theorem r24_9_0 : RowBound 24 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x340f0180d020690540001806034000340601800474c400412470040340d034000509d) witnessBook_valid (by decide)
private theorem top24_9 : TopBound 24 9 10 := singleTop r24_9_0
private theorem r24_10_0 : RowBound 24 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x5000010180340047c0d044120180f0383d0500a000060102300008008044780d0200010c14055040502600014) witnessBook_valid (by decide)
private theorem top24_10 : TopBound 24 10 11 := singleTop r24_10_0
private theorem r24_11_0 : RowBound 24 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x17405398003e09d484001700d0011c034510009d00d200181f0f403098910e00100cdd274000341e078000781e000431449308c0305000) witnessBook_valid (by decide)
private theorem top24_11 : TopBound 24 11 12 := singleTop r24_11_0
private theorem r24_12_0 : RowBound 24 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x540d48801034141c03202003018040506100c080301e0047712808034030082605c1407801034b10981400c32) witnessBook_valid (by decide)
private theorem r24_12_10 : RowBound 24 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x1424803004381944a00c610c80d05014008140500d05014) witnessBook_valid (by decide)
private theorem top24_12 : TopBound 24 12 13 := singleTop (joinRows r24_12_0 r24_12_10)
private theorem r24_13_0 : RowBound 24 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x1304e0181e0e81f09800275240780000c9d0340000d230781e078430e0380040005003) witnessBook_valid (by decide)
private theorem r24_13_9 : RowBound 24 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0xc14004611dc03184b00502a004000e01f00c000e0380e0000e0670fc00498430e0000cc141380d4949d004ca2884a) witnessBook_valid (by decide)
private theorem top24_13 : TopBound 24 13 14 := singleTop (joinRows r24_13_0 r24_13_9)
private theorem r24_14_0 : RowBound 24 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x2006019270985d0500b0000426c280000e034262e81405000314140f4020351b00014) witnessBook_valid (by decide)
private theorem r24_14_9 : RowBound 24 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0x500010c45174000b89d0b800024140500205014034140500d0500205043000450c4450002e0f4650001703804010110084510c0d02000018120340011414) witnessBook_valid (by decide)
private theorem top24_14 : TopBound 24 14 15 := singleTop (joinRows r24_14_0 r24_14_9)
private theorem r24_15_0 : RowBound 24 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0xd0483d0109d128000340d034002601400017004a21291b03400) witnessBook_valid (by decide)
private theorem r24_15_8 : RowBound 24 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0xd19c150002e0100d0002e19d2d000860e00003445274004b0b04ac00128010500d01045034172c401314321140d114450349d004ca4a9290000f0180d00045054450000d018000340d034000340601806128494a004) witnessBook_valid (by decide)
private theorem top24_15 : TopBound 24 15 16 := singleTop (joinRows r24_15_0 r24_15_8)
private theorem r24_16_0 : RowBound 24 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0x721c1200c3d0308b0340e4b808068c3088c50504205c030503d) witnessBook_valid (by decide)
private theorem r24_16_8 : RowBound 24 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0x505c05c4e0200d018120343a2b41431817174140f8110480603c0e4a0140f45d0500307c451140600c2e078b0170031a0610500400c0c0201e05c034bc4a17445018451141e07c514a03a0b8060180816c080442605006018061380d0491f01003018060180600c06) witnessBook_valid (by decide)
private theorem top24_16 : TopBound 24 16 17 := singleTop (joinRows r24_16_0 r24_16_8)
private theorem r24_17_0 : RowBound 24 17 0 7 :=
  rowBound_of_block (width := 10) (data := 0xbc03400431310040e4c0080340d0340000c62) witnessBook_valid (by decide)
private theorem r24_17_7 : RowBound 24 17 7 14 :=
  rowBound_of_block (width := 10) (data := 0x100c331144516c03078010dc1f00c770344501c0807801034141dc770009d00c5b0001e034030013301012000910200d0010a0340f03420018060189d0f40c00c06018064c803000070340b00008) witnessBook_valid (by decide)
private theorem r24_17_14 : RowBound 24 17 14 17 :=
  rowBound_of_block (width := 10) (data := 0x340e00c0814c080180301c2d0880d00c9b020000340d0340001806034000340d03400034090500001006018004280e034001dc14) witnessBook_valid (by decide)
private theorem top24_17 : TopBound 24 17 18 := singleTop (joinRows r24_17_0 (joinRows r24_17_7 r24_17_14))
private theorem r24_18_0 : RowBound 24 18 0 7 :=
  rowBound_of_block (width := 10) (data := 0x70080b00c080480023c0c010d638d1b00003) witnessBook_valid (by decide)
private theorem r24_18_7 : RowBound 24 18 7 14 :=
  rowBound_of_block (width := 10) (data := 0x3800045034450001e078380006e330030500d0201e0080c0980d174030b8000b803078002449d00c00034114280a01806010260500d0000d018060000d0343503006018081740800c004d03546c00) witnessBook_valid (by decide)
private theorem r24_18_14 : RowBound 24 18 14 18 :=
  rowBound_of_block (width := 10) (data := 0xc0002c91020000280d0300000c0703400094030480f4dc03138060180600c071381203c0303004001394e006000060900d000510105c00137009360100d0209102c0f0088d4d40d) witnessBook_valid (by decide)
private theorem top24_18 : TopBound 24 18 19 := singleTop (joinRows r24_18_0 (joinRows r24_18_7 r24_18_14))
private theorem r24_19_0 : RowBound 24 19 0 6 :=
  rowBound_of_block (width := 10) (data := 0x1806000064e90c0111b05000) witnessBook_valid (by decide)
private theorem r24_19_6 : RowBound 24 19 6 12 :=
  rowBound_of_block (width := 10) (data := 0x9d4ec1e0781e0189d1449d08c004a0110480003c0e374000e80d00006034080001506c4e01898314c50980c018010203f02000018060e000) witnessBook_valid (by decide)
private theorem r24_19_12 : RowBound 24 19 12 18 :=
  rowBound_of_block (width := 10) (data := 0x6018000e0072740003c8703000018060180001c06018060180601806018060180601806018060591c0049d03c0d1380601806004a0314040001410c0e0005b02006000434f843000650e0002741e07800018b00e0004f461050150780101c06010144f026) witnessBook_valid (by decide)
private theorem r24_19_18 : RowBound 24 19 18 19 :=
  rowBound_of_block (width := 10) (data := 0x1806020000209d0440022cbc030000180846c00) witnessBook_valid (by decide)
private theorem top24_19 : TopBound 24 19 20 := singleTop (joinRows (joinRows r24_19_0 r24_19_6) (joinRows r24_19_12 r24_19_18))
private theorem r24_20_0 : RowBound 24 20 0 6 :=
  rowBound_of_block (width := 10) (data := 0x3412284010340d034d605022) witnessBook_valid (by decide)
private theorem r24_20_6 : RowBound 24 20 6 12 :=
  rowBound_of_block (width := 10) (data := 0x2e2c0b0004382c00d0781e0782e0500d00843034170f40d2b40d14401034872c8510340f0180d021400540d018060040d03406018060093f) witnessBook_valid (by decide)
private theorem r24_20_12 : RowBound 24 20 12 18 :=
  rowBound_of_block (width := 10) (data := 0x6018060041e4cc040f40f0354100406018e30880d0481f0101e49c4a018060189803412088040340d034010340d034060180d034010340d3a0140e00211408034060480d0e0020504a0e02e0041f034912740d2201e004b0034b10540d09804034140781e) witnessBook_valid (by decide)
private theorem r24_20_18 : RowBound 24 20 18 20 :=
  rowBound_of_block (width := 10) (data := 0xd03c06004080781507814260290040f0180d020290540d018060080d0340d0340d0340d008060180d0340d) witnessBook_valid (by decide)
private theorem top24_20 : TopBound 24 20 21 := singleTop (joinRows (joinRows r24_20_0 r24_20_6) (joinRows r24_20_12 r24_20_18))
private theorem r24_21_0 : RowBound 24 21 0 6 :=
  rowBound_of_block (width := 10) (data := 0x201128414054380040003414) witnessBook_valid (by decide)
private theorem r24_21_6 : RowBound 24 21 6 12 :=
  rowBound_of_block (width := 10) (data := 0x4ac5c0b0000e09307800050670f4002513e0e000508140500d010a60041726c0d00c120180f03803050000180600c0005008034002840d) witnessBook_valid (by decide)
private theorem r24_21_12 : RowBound 24 21 12 18 :=
  rowBound_of_block (width := 10) (data := 0x80340400c010789b010030282d0200100c9b034080443d0503a0985501806020c5020114701400051050ca0000d03c060000821c15000142740d0004505c0e0000404415000a1034030e03d3285100c9d1441e07803050140500100c14034140500305001) witnessBook_valid (by decide)
private theorem r24_21_18 : RowBound 24 21 18 21 :=
  rowBound_of_block (width := 10) (data := 0x500d0043d034171440d0e03d00414034044e80d05d43004000480603c000781407800050a9044000180f0380005003018000101e00c000980d04400028060180000c14) witnessBook_valid (by decide)
private theorem top24_21 : TopBound 24 21 22 := singleTop (joinRows (joinRows r24_21_0 r24_21_6) (joinRows r24_21_12 r24_21_18))
private theorem r24_22_0 : RowBound 24 22 0 5 :=
  rowBound_of_block (width := 10) (data := 0x51402510a1000d6) witnessBook_valid (by decide)
private theorem r24_22_5 : RowBound 24 22 5 10 :=
  rowBound_of_block (width := 10) (data := 0x31800170c50340046c9d26c030181b4701f00c27000e326c1f0011b0340346c5d068000f843) witnessBook_valid (by decide)
private theorem r24_22_10 : RowBound 24 22 10 15 :=
  rowBound_of_block (width := 10) (data := 0x12d0503110c450990a098dd0f5420a01418400195484a00000c9d0780046c030a802315471dc5d4f01e050020c8050000307c6e0001e00d1b001211747751843008a108c14) witnessBook_valid (by decide)
private theorem r24_22_15 : RowBound 24 22 15 20 :=
  rowBound_of_block (width := 10) (data := 0x260000191c10c000781e3140006d4c23c00284a10fc0046c034751e0780200cae0354b430030e0022851b00c500002837477000232743d0011b0f80d0001f1dc6c0f4031841f1752800d4a174c55240307c6e47c00334a21140047c9d034002c89b46c00) witnessBook_valid (by decide)
private theorem r24_22_20 : RowBound 24 22 20 22 :=
  rowBound_of_block (width := 10) (data := 0xd6000031dc5d0002600c140011b46c030011b46cd6000a10501a0081f07c0d380882c438008a20e40d3590c03438008a1) witnessBook_valid (by decide)
private theorem top24_22 : TopBound 24 22 23 := singleTop (joinRows (joinRows r24_22_0 r24_22_5) (joinRows r24_22_10 (joinRows r24_22_15 r24_22_20)))
private theorem r24_23_0 : RowBound 24 23 0 5 :=
  rowBound_of_block (width := 10) (data := 0x4a110c1405000) witnessBook_valid (by decide)
private theorem r24_23_5 : RowBound 24 23 5 10 :=
  rowBound_of_block (width := 10) (data := 0x540d00004034140002602007018040506e098030301b0347700c000341400c0005c1400026) witnessBook_valid (by decide)
private theorem r24_23_10 : RowBound 24 23 10 15 :=
  rowBound_of_block (width := 10) (data := 0x5014034000500d0500003414050000c8380014d0e924000280781400043004140c84a1dc030981e0043200c141287100cce4f4010500310c0005014034000500d05000) witnessBook_valid (by decide)
private theorem r24_23_15 : RowBound 24 23 15 20 :=
  rowBound_of_block (width := 10) (data := 0x2007018040504300443050153140801c060041410c260000c3440d00026398140000853c080014e0345d00003034002744a00c0012807020000200d0500000c170502600c2605004018030202605c1400c260349d0c84a0500d0103d034171440d27426) witnessBook_valid (by decide)
private theorem r24_23_20 : RowBound 24 23 20 23 :=
  rowBound_of_block (width := 10) (data := 0x3906ce600003274140003200c140003d510030001b050d60000d0500000c140500005003050000341400c00050140340005001034e30100d05028098010344a0540d38c040340154043) witnessBook_valid (by decide)
private theorem top24_23 : TopBound 24 23 24 := singleTop (joinRows (joinRows r24_23_0 r24_23_5) (joinRows r24_23_10 (joinRows r24_23_15 r24_23_20)))

theorem span24_0 : TopBound 24 0 24 := (joinTops (joinTops (joinTops (joinTops top24_0 (joinTops top24_1 top24_2)) (joinTops top24_3 (joinTops top24_4 top24_5))) (joinTops (joinTops top24_6 (joinTops top24_7 top24_8)) (joinTops top24_9 (joinTops top24_10 top24_11)))) (joinTops (joinTops (joinTops top24_12 (joinTops top24_13 top24_14)) (joinTops top24_15 (joinTops top24_16 top24_17))) (joinTops (joinTops top24_18 (joinTops top24_19 top24_20)) (joinTops top24_21 (joinTops top24_22 top24_23)))))

end CoverFive.Finite
