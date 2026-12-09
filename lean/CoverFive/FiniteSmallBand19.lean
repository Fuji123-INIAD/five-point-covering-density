import CoverFive.FiniteBook

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem r19_0_0 : RowBound 19 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top19_0 : TopBound 19 0 1 := singleTop r19_0_0
private theorem r19_1_0 : RowBound 19 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top19_1 : TopBound 19 1 2 := singleTop r19_1_0
private theorem r19_2_0 : RowBound 19 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top19_2 : TopBound 19 2 3 := singleTop r19_2_0
private theorem r19_3_0 : RowBound 19 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top19_3 : TopBound 19 3 4 := singleTop r19_3_0
private theorem r19_4_0 : RowBound 19 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x1901000) witnessBook_valid (by decide)
private theorem top19_4 : TopBound 19 4 5 := singleTop r19_4_0
private theorem r19_5_0 : RowBound 19 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x18000040001800) witnessBook_valid (by decide)
private theorem top19_5 : TopBound 19 5 6 := singleTop r19_5_0
private theorem r19_6_0 : RowBound 19 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x18020000300000) witnessBook_valid (by decide)
private theorem top19_6 : TopBound 19 6 7 := singleTop r19_6_0
private theorem r19_7_0 : RowBound 19 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x403004000040600002004010040800c00) witnessBook_valid (by decide)
private theorem top19_7 : TopBound 19 7 8 := singleTop r19_7_0
private theorem r19_8_0 : RowBound 19 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x30c8012683100c001440600c0010c0600099260980100525c00) witnessBook_valid (by decide)
private theorem top19_8 : TopBound 19 8 9 := singleTop r19_8_0
private theorem r19_9_0 : RowBound 19 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0x6c000a43a27000098000080126c0005c0000000000000040600004020000100004400) witnessBook_valid (by decide)
private theorem top19_9 : TopBound 19 9 10 := singleTop r19_9_0
private theorem r19_10_0 : RowBound 19 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0xc838000980a087000010000101011000000080604800000000000002c0f0000e00000) witnessBook_valid (by decide)
private theorem top19_10 : TopBound 19 10 11 := singleTop r19_10_0
private theorem r19_11_0 : RowBound 19 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x781e0780027426274000781e0001e138510002300c1e0781e064030781e0780100c1e07800264060e00025c0600029064470100314400) witnessBook_valid (by decide)
private theorem top19_11 : TopBound 19 11 12 := singleTop r19_11_0
private theorem r19_12_0 : RowBound 19 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x780100001010110002600403078040781900c0100401004010040001803008000180600001010040101400c00) witnessBook_valid (by decide)
private theorem r19_12_10 : RowBound 19 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x220c8030049d0980400c330c80007801008000100d05000) witnessBook_valid (by decide)
private theorem top19_12 : TopBound 19 12 13 := singleTop (joinRows r19_12_0 r19_12_10)
private theorem r19_13_0 : RowBound 19 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x274000185b16c001780001801020000080000000000000180600006070000040005000) witnessBook_valid (by decide)
private theorem r19_13_9 : RowBound 19 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0xc000041e004000180405000004000e01e00c000189e0c4000d8000000000000000000000007802000060040800015) witnessBook_valid (by decide)
private theorem top19_13 : TopBound 19 13 14 := singleTop (joinRows r19_13_0 r19_13_9)
private theorem r19_14_0 : RowBound 19 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x9806000430685b000060000107c01000000180601800000000000027c020005600000) witnessBook_valid (by decide)
private theorem r19_14_9 : RowBound 19 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0xc8020001e0040600004198020001a0001e078060009e0f447000000780101800008290380000000000000000000000) witnessBook_valid (by decide)
private theorem top19_14 : TopBound 19 14 15 := singleTop (joinRows r19_14_0 r19_14_9)
private theorem r19_15_0 : RowBound 19 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0x40100101806018000040600400004060000200401004a001000) witnessBook_valid (by decide)
private theorem r19_15_8 : RowBound 19 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0x110c01000990180600001288010000114400008970180001801284000080100401004010040100401004010e8980780416c4300451260040004e010010000102c0f0009d010000080102000010042789e0049e26404) witnessBook_valid (by decide)
private theorem top19_15 : TopBound 19 15 16 := singleTop (joinRows r19_15_0 r19_15_8)
private theorem r19_16_0 : RowBound 19 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0x141640100c0602c00284060180028806000a3018060180301800) witnessBook_valid (by decide)
private theorem r19_16_8 : RowBound 19 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0x1806004980200a064040709f004060180600006018060000601806000060180600003018000180600c0001806018000189a26c0400c010201f01803018a5290230641e16c29278060188b0005103808000080180600026034000680a01800010030cc3d1440600c51) witnessBook_valid (by decide)
private theorem top19_16 : TopBound 19 16 17 := singleTop (joinRows r19_16_0 r19_16_8)
private theorem r19_17_0 : RowBound 19 17 0 7 :=
  rowBound_of_block (width := 10) (data := 0x40600008018000180000c00) witnessBook_valid (by decide)
private theorem r19_17_7 : RowBound 19 17 7 14 :=
  rowBound_of_block (width := 10) (data := 0x100c0003c3800800018010180000c330000e078010000101806000750008700c190005b25c0300009000000000000000000000009d05000044120180003831000472600600003000020040600008) witnessBook_valid (by decide)
private theorem r19_17_14 : RowBound 19 17 14 17 :=
  rowBound_of_block (width := 10) (data := 0x640000c08024000440305000158a600c000200000801260000484701000008010180001800000000000000000000000000000000) witnessBook_valid (by decide)
private theorem top19_17 : TopBound 19 17 18 := singleTop (joinRows r19_17_0 (joinRows r19_17_7 r19_17_14))
private theorem r19_18_0 : RowBound 19 18 0 7 :=
  rowBound_of_block (width := 10) (data := 0x80600c000000000000018060000800000) witnessBook_valid (by decide)
private theorem r19_18_7 : RowBound 19 18 7 14 :=
  rowBound_of_block (width := 10) (data := 0x30540007801008000180a0200009800078031b4000105100c000002809817000040101100000000000000000000000320c0000108b0140000400004a71d400) witnessBook_valid (by decide)
private theorem r19_18_14 : RowBound 19 18 14 18 :=
  rowBound_of_block (width := 10) (data := 0x1006000032640e0005100c140000401803000010000101004000040100100001018060000000897010000680101800008a802000) witnessBook_valid (by decide)
private theorem top19_18 : TopBound 19 18 19 := singleTop (joinRows r19_18_0 (joinRows r19_18_7 r19_18_14))

theorem span19_0 : TopBound 19 0 19 := (joinTops (joinTops (joinTops (joinTops top19_0 top19_1) (joinTops top19_2 top19_3)) (joinTops (joinTops top19_4 top19_5) (joinTops top19_6 (joinTops top19_7 top19_8)))) (joinTops (joinTops (joinTops top19_9 top19_10) (joinTops top19_11 (joinTops top19_12 top19_13))) (joinTops (joinTops top19_14 top19_15) (joinTops top19_16 (joinTops top19_17 top19_18)))))
private theorem r20_0_0 : RowBound 20 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top20_0 : TopBound 20 0 1 := singleTop r20_0_0
private theorem r20_1_0 : RowBound 20 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top20_1 : TopBound 20 1 2 := singleTop r20_1_0
private theorem r20_2_0 : RowBound 20 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top20_2 : TopBound 20 2 3 := singleTop r20_2_0
private theorem r20_3_0 : RowBound 20 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top20_3 : TopBound 20 3 4 := singleTop r20_3_0
private theorem r20_4_0 : RowBound 20 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0xd0380d) witnessBook_valid (by decide)
private theorem top20_4 : TopBound 20 4 5 := singleTop r20_4_0
private theorem r20_5_0 : RowBound 20 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x1c0d0040000401) witnessBook_valid (by decide)
private theorem top20_5 : TopBound 20 5 6 := singleTop r20_5_0
private theorem r20_6_0 : RowBound 20 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x300000801018020180200002) witnessBook_valid (by decide)
private theorem top20_6 : TopBound 20 6 7 := singleTop r20_6_0
private theorem r20_7_0 : RowBound 20 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x3c01008000340100001004060180100400) witnessBook_valid (by decide)
private theorem top20_7 : TopBound 20 7 8 := singleTop r20_7_0
private theorem r20_8_0 : RowBound 20 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x14034040040d05c11048060080e02806018010200d0100804415) witnessBook_valid (by decide)
private theorem top20_8 : TopBound 20 8 9 := singleTop r20_8_0
private theorem r20_9_0 : RowBound 20 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0xe4ad004292b052098000046c00400144012ac00008aa00401004011700d068002a422) witnessBook_valid (by decide)
private theorem top20_9 : TopBound 20 9 10 := singleTop r20_9_0
private theorem r20_10_0 : RowBound 20 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x5000008010b8000b814034020500d05014034020005c0040d0000200802008020200012c010200d050170000d) witnessBook_valid (by decide)
private theorem top20_10 : TopBound 20 10 11 := singleTop r20_10_0
private theorem r20_11_0 : RowBound 20 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x5001008000b82e070002c001000010781e0001e004af1941e0781e078010040100401004002b806008001684b0000106c0d0a41c06800) witnessBook_valid (by decide)
private theorem top20_11 : TopBound 20 11 12 := singleTop r20_11_0
private theorem r20_12_0 : RowBound 20 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x98b1098010781e0781e05c0e010040441506408034060040d0a008018060083202c0f010010380d064142c032) witnessBook_valid (by decide)
private theorem r20_12_10 : RowBound 20 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x142c026004262c8262742e06814034140080d0501403414) witnessBook_valid (by decide)
private theorem top20_12 : TopBound 20 12 13 := singleTop (joinRows r20_12_0 r20_12_10)
private theorem r20_13_0 : RowBound 20 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x340f0180d02052004000180600400004060180000801034122cc010340d0040000401) witnessBook_valid (by decide)
private theorem r20_13_9 : RowBound 20 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x1080d00415034260100d0505200400004b1004002d00d0fc0000401050000082e034000ac0100401004010040100401) witnessBook_valid (by decide)
private theorem top20_13 : TopBound 20 13 14 := singleTop (joinRows r20_13_0 r20_13_9)
private theorem r20_14_0 : RowBound 20 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x98060180816c0204406000060040200006018060080601c0000801190020380200002) witnessBook_valid (by decide)
private theorem r20_14_9 : RowBound 20 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0x500000801020000181203400008012b4022d4110480603c0e2b4020140200026004060002e07002000020080200802008020080209800018011140000851) witnessBook_valid (by decide)
private theorem top20_14 : TopBound 20 14 15 := singleTop (joinRows r20_14_0 r20_14_9)
private theorem r20_15_0 : RowBound 20 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0xf0341f00406018002d8010080012801000010040d28c0100400) witnessBook_valid (by decide)
private theorem r20_15_8 : RowBound 20 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0xe0040200008018060002d004020000d004000040d018000340d004000040105065010060180b0f4010343200401004010040100401004010000d0b8020005b0040d000b22d0000045b004001d0040480a07c0103404) witnessBook_valid (by decide)
private theorem top20_15 : TopBound 20 15 16 := singleTop (joinRows r20_15_0 r20_15_8)
private theorem r20_16_0 : RowBound 20 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0xd0340d0040603435030060080807c1f0f40101c0d02c1203c04) witnessBook_valid (by decide)
private theorem r20_16_8 : RowBound 20 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0x1c0d02c010206b0280d0304a07c010340b0480f2ec022e806018062e40707c0203c041a45c004060180607c0d048510041a0341e0100d0201f02c0f0108d0b81e078011145b0a41a0f4b80b8140340216c08030b7034260342e0041a148222b40d0443d0280601804) witnessBook_valid (by decide)
private theorem top20_16 : TopBound 20 16 17 := singleTop (joinRows r20_16_0 r20_16_8)
private theorem r20_17_0 : RowBound 20 17 0 7 :=
  rowBound_of_block (width := 10) (data := 0x107c000085700401004010180601800018bc) witnessBook_valid (by decide)
private theorem r20_17_7 : RowBound 20 17 7 14 :=
  rowBound_of_block (width := 10) (data := 0x10040100401004010040100401004be0501e0380816c01018062f4190001e078010000114806000b00b8140000200407000040509d0f81c004290184b088142b4010480603c0e0000103c0100008) witnessBook_valid (by decide)
private theorem r20_17_14 : RowBound 20 17 14 17 :=
  rowBound_of_block (width := 10) (data := 0x3006004081700808811034570040c0180602000004060040012c1203c000041f0040001801018000080601800018010180000806) witnessBook_valid (by decide)
private theorem top20_17 : TopBound 20 17 18 := singleTop (joinRows r20_17_0 (joinRows r20_17_7 r20_17_14))
private theorem r20_18_0 : RowBound 20 18 0 7 :=
  rowBound_of_block (width := 10) (data := 0x200802008020340001801018060180d0000d) witnessBook_valid (by decide)
private theorem r20_18_7 : RowBound 20 18 7 14 :=
  rowBound_of_block (width := 10) (data := 0xd0000d0040d00002018060000d004520501e05c520080d01812034980b800078010080006c4b034000700d0ac02034c00100d0502e000020043d0000d2c0520080d010bf03417008001440103400) witnessBook_valid (by decide)
private theorem r20_18_14 : RowBound 20 18 14 18 :=
  rowBound_of_block (width := 10) (data := 0x340000801020000541c050000080103c0003408034020180d0340d0340d034020340d0180603402000060044b00004304020003d0040600002008020080200802008020080200802) witnessBook_valid (by decide)
private theorem top20_18 : TopBound 20 18 19 := singleTop (joinRows r20_18_0 (joinRows r20_18_7 r20_18_14))
private theorem r20_19_0 : RowBound 20 19 0 6 :=
  rowBound_of_block (width := 10) (data := 0x2806000010200d0100804400) witnessBook_valid (by decide)
private theorem r20_19_6 : RowBound 20 19 6 12 :=
  rowBound_of_block (width := 10) (data := 0x140781e004511d0ad06cb00a400050010080003414050000a40100001308b00001a004090c894064980c8010040100401004000480600800) witnessBook_valid (by decide)
private theorem r20_19_12 : RowBound 20 19 12 18 :=
  rowBound_of_block (width := 10) (data := 0x11004000040e30c000a4b00040000412018000380101806010290501a06401044a8028060180400401004010040100401004010040100401000112a80200032004060000819002000151440000423004000180d02000004260341e06401038040101105432) witnessBook_valid (by decide)
private theorem r20_19_18 : RowBound 20 19 18 19 :=
  rowBound_of_block (width := 10) (data := 0x34010080005c1b034000c80100800010bc03400) witnessBook_valid (by decide)
private theorem top20_19 : TopBound 20 19 20 := singleTop (joinRows (joinRows r20_19_0 r20_19_6) (joinRows r20_19_12 r20_19_18))

theorem span20_0 : TopBound 20 0 20 := (joinTops (joinTops (joinTops (joinTops top20_0 top20_1) (joinTops top20_2 (joinTops top20_3 top20_4))) (joinTops (joinTops top20_5 top20_6) (joinTops top20_7 (joinTops top20_8 top20_9)))) (joinTops (joinTops (joinTops top20_10 top20_11) (joinTops top20_12 (joinTops top20_13 top20_14))) (joinTops (joinTops top20_15 top20_16) (joinTops top20_17 (joinTops top20_18 top20_19)))))
private theorem r21_0_0 : RowBound 21 0 0 0 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top21_0 : TopBound 21 0 1 := singleTop r21_0_0
private theorem r21_1_0 : RowBound 21 1 0 1 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top21_1 : TopBound 21 1 2 := singleTop r21_1_0
private theorem r21_2_0 : RowBound 21 2 0 2 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top21_2 : TopBound 21 2 3 := singleTop r21_2_0
private theorem r21_3_0 : RowBound 21 3 0 3 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top21_3 : TopBound 21 3 4 := singleTop r21_3_0
private theorem r21_4_0 : RowBound 21 4 0 4 :=
  rowBound_of_block (width := 10) (data := 0x401) witnessBook_valid (by decide)
private theorem top21_4 : TopBound 21 4 5 := singleTop r21_4_0
private theorem r21_5_0 : RowBound 21 5 0 5 :=
  rowBound_of_block (width := 10) (data := 0x20080040003414) witnessBook_valid (by decide)
private theorem top21_5 : TopBound 21 5 6 := singleTop r21_5_0
private theorem r21_6_0 : RowBound 21 6 0 6 :=
  rowBound_of_block (width := 10) (data := 0x200002008000020040000001) witnessBook_valid (by decide)
private theorem top21_6 : TopBound 21 6 7 := singleTop r21_6_0
private theorem r21_7_0 : RowBound 21 7 0 7 :=
  rowBound_of_block (width := 10) (data := 0x200600007004000040000800) witnessBook_valid (by decide)
private theorem top21_7 : TopBound 21 7 8 := singleTop r21_7_0
private theorem r21_8_0 : RowBound 21 8 0 8 :=
  rowBound_of_block (width := 10) (data := 0x38030100005408034000480d02006018c402c030040003414) witnessBook_valid (by decide)
private theorem top21_8 : TopBound 21 8 9 := singleTop r21_8_0
private theorem r21_9_0 : RowBound 21 9 0 9 :=
  rowBound_of_block (width := 10) (data := 0xc1405001050030340003401008000500800400004140040c2980d00401004000500d) witnessBook_valid (by decide)
private theorem top21_9 : TopBound 21 9 10 := singleTop r21_9_0
private theorem r21_10_0 : RowBound 21 10 0 10 :=
  rowBound_of_block (width := 10) (data := 0x50000043a0040031c140001c0f4380001931800000000000000008008000a801020003143d000190040000014) witnessBook_valid (by decide)
private theorem top21_10 : TopBound 21 10 11 := singleTop r21_10_0
private theorem r21_11_0 : RowBound 21 11 0 11 :=
  rowBound_of_block (width := 10) (data := 0x5002000380041e00014088000701e078000640007c0101000008000000000000020c800032244000040007000) witnessBook_valid (by decide)
private theorem top21_11 : TopBound 21 11 12 := singleTop r21_11_0
private theorem r21_12_0 : RowBound 21 12 0 10 :=
  rowBound_of_block (width := 10) (data := 0x4010040100401004010540d0ec03034140040001c06004000040803000008010200d0500100c140040000401) witnessBook_valid (by decide)
private theorem r21_12_10 : RowBound 21 12 10 12 :=
  rowBound_of_block (width := 10) (data := 0x44f004000984a09800004010e000008610780005001) witnessBook_valid (by decide)
private theorem top21_12 : TopBound 21 12 13 := singleTop (joinRows r21_12_0 r21_12_10)
private theorem r21_13_0 : RowBound 21 13 0 9 :=
  rowBound_of_block (width := 10) (data := 0x44120180f0385105000018030100005008034003240d020110c414054030040003414) witnessBook_valid (by decide)
private theorem r21_13_9 : RowBound 21 13 9 13 :=
  rowBound_of_block (width := 10) (data := 0x5014004140500d0500303414004000e03e32800228cb070000504f0fc000703d078000641405003010ca0041700c0d) witnessBook_valid (by decide)
private theorem top21_13 : TopBound 21 13 14 := singleTop (joinRows r21_13_0 r21_13_9)
private theorem r21_14_0 : RowBound 21 14 0 9 :=
  rowBound_of_block (width := 10) (data := 0x60180b000030340000000000000000802800010cc020000440d000020040000001) witnessBook_valid (by decide)
private theorem r21_14_9 : RowBound 21 14 9 14 :=
  rowBound_of_block (width := 10) (data := 0xc0006c1703800010110540000c0d000020040300074034170000200400000000000000000000000000132800114450080007801050000180c0040000414) witnessBook_valid (by decide)
private theorem top21_14 : TopBound 21 14 15 := singleTop (joinRows r21_14_0 r21_14_9)
private theorem r21_15_0 : RowBound 21 15 0 8 :=
  rowBound_of_block (width := 10) (data := 0x204b018000180000000000000200800008004000040000800) witnessBook_valid (by decide)
private theorem r21_15_8 : RowBound 21 15 8 15 :=
  rowBound_of_block (width := 10) (data := 0x14070000340f018000201c05400050010000101006000081e801000010000207045000080042a00002000000000000000000000000d1d000020010080005004000081280b00004) witnessBook_valid (by decide)
private theorem top21_15 : TopBound 21 15 16 := singleTop (joinRows r21_15_0 r21_15_8)
private theorem r21_16_0 : RowBound 21 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0x174080180001c0802000020080205d07c1f020080040003414) witnessBook_valid (by decide)
private theorem r21_16_8 : RowBound 21 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0x80200800008020080000802008000080440d0001f03006000081740800011034140f41c104060180819008044050503a0e00132807020610200d05001000610f4450001f0204e0003d098cd0000807c0800032070140340818401030550340e0205702006018c1) witnessBook_valid (by decide)
private theorem top21_16 : TopBound 21 16 17 := singleTop (joinRows r21_16_0 r21_16_8)
private theorem r21_17_0 : RowBound 21 17 0 7 :=
  rowBound_of_block (width := 10) (data := 0x800400004ce004080200800401004001740d) witnessBook_valid (by decide)
private theorem r21_17_7 : RowBound 21 17 7 14 :=
  rowBound_of_block (width := 10) (data := 0x10e01e00c120284a020010102a0340100401004010040100401004010001e0780200008004d000019128cf00001020010001926c030547e0200100c040501707008004060480d000080040200008) witnessBook_valid (by decide)
private theorem r21_17_14 : RowBound 21 17 14 17 :=
  rowBound_of_block (width := 10) (data := 0x200802001020080200802008020010200802000034010080001c0d02c00020010080003003004000040600c0012c0800400004d1) witnessBook_valid (by decide)
private theorem top21_17 : TopBound 21 17 18 := singleTop (joinRows r21_17_0 (joinRows r21_17_7 r21_17_14))
private theorem r21_18_0 : RowBound 21 18 0 7 :=
  rowBound_of_block (width := 10) (data := 0x800800028010200001807000030040000014) witnessBook_valid (by decide)
private theorem r21_18_7 : RowBound 21 18 7 14 :=
  rowBound_of_block (width := 10) (data := 0x140001e034110000a018060006e0500007801054000080700c000500100000000000000000000000000981c0002a138d2000510700d0000103401000030500005c0e0100004415000000000000000) witnessBook_valid (by decide)
private theorem r21_18_14 : RowBound 21 18 14 18 :=
  rowBound_of_block (width := 10) (data := 0x20000040a004002440305c000040800400028080000601807000d30340e00008174080000601c0000000000000000000000000000000000004008000100101000018060080000c01) witnessBook_valid (by decide)
private theorem top21_18 : TopBound 21 18 19 := singleTop (joinRows r21_18_0 (joinRows r21_18_7 r21_18_14))
private theorem r21_19_0 : RowBound 21 19 0 6 :=
  rowBound_of_block (width := 10) (data := 0x20060006402c000040003400) witnessBook_valid (by decide)
private theorem r21_19_6 : RowBound 21 19 6 12 :=
  rowBound_of_block (width := 10) (data := 0x5019078000c819144000c800000000000000000000000500200014004140000d00c000242a1b8000cc000380100c00008000000000000) witnessBook_valid (by decide)
private theorem r21_19_12 : RowBound 21 19 12 18 :=
  rowBound_of_block (width := 10) (data := 0x80080000c010640005003008000200100c000340800006280c5000140cc0e0001f020060004b0000f0042a0000235004000080040b0000200000000000000000000000000000000003064000505100c000180f03800050c70000100c01000490100300001) witnessBook_valid (by decide)
private theorem r21_19_18 : RowBound 21 19 18 19 :=
  rowBound_of_block (width := 10) (data := 0x0) witnessBook_valid (by decide)
private theorem top21_19 : TopBound 21 19 20 := singleTop (joinRows (joinRows r21_19_0 r21_19_6) (joinRows r21_19_12 r21_19_18))
private theorem r21_20_0 : RowBound 21 20 0 6 :=
  rowBound_of_block (width := 10) (data := 0x200c12c010200d0040000401) witnessBook_valid (by decide)
private theorem r21_20_6 : RowBound 21 20 6 12 :=
  rowBound_of_block (width := 10) (data := 0x414004000709b0700000401050000083d064000c80100401004010040100401034140500d0501400400034c4004000040801c0000801) witnessBook_valid (by decide)
private theorem r21_20_12 : RowBound 21 20 12 18 :=
  rowBound_of_block (width := 10) (data := 0x10040100401004010040100401004010040100408030d10343d0c8010500d0201f0200c15c010000d0500100001034ce00008330010000105c1400002004140000603008000020040d3181900414034042cc0d05c310041405001034140500d0501403401) witnessBook_valid (by decide)
private theorem r21_20_18 : RowBound 21 20 18 20 :=
  rowBound_of_block (width := 10) (data := 0x414004000500d0500000414004000500d0500000401034000080d0500007001034000080d1740003401) witnessBook_valid (by decide)
private theorem top21_20 : TopBound 21 20 21 := singleTop (joinRows (joinRows r21_20_0 r21_20_6) (joinRows r21_20_12 r21_20_18))

theorem span21_0 : TopBound 21 0 21 := (joinTops (joinTops (joinTops (joinTops top21_0 top21_1) (joinTops top21_2 (joinTops top21_3 top21_4))) (joinTops (joinTops top21_5 top21_6) (joinTops top21_7 (joinTops top21_8 top21_9)))) (joinTops (joinTops (joinTops top21_10 top21_11) (joinTops top21_12 (joinTops top21_13 top21_14))) (joinTops (joinTops top21_15 (joinTops top21_16 top21_17)) (joinTops top21_18 (joinTops top21_19 top21_20)))))

end CoverFive.Finite
