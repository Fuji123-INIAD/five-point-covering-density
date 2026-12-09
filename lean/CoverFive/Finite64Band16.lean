import CoverFive.FiniteBook

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem r64_16_0 : RowBound 64 16 0 8 :=
  rowBound_of_block (width := 10) (data := 0xd0340d00c060346403006018081381f0f45801c0d02c0303c04) witnessBook_valid (by decide)
private theorem r64_16_8 : RowBound 64 16 8 16 :=
  rowBound_of_block (width := 10) (data := 0x1c0d02c4a021c20280d0303d1c0070340b0480f2680c1d0060180615c0707c1203c03138386640600c061380d048030109a0342600c0d0201f02c030108d0b8230640d0b82911445024b8098140340816c08031c1034260342e0687466442700030443d0280600c04) witnessBook_valid (by decide)
private theorem top64_16 : TopBound 64 16 17 := singleTop (joinRows r64_16_0 r64_16_8)
private theorem r64_17_0 : RowBound 64 17 0 7 :=
  rowBound_of_block (width := 10) (data := 0x380e0000e0380040601808018060180000d96) witnessBook_valid (by decide)
private theorem r64_17_7 : RowBound 64 17 7 14 :=
  rowBound_of_block (width := 10) (data := 0x100c040e00f03403018010183800c33051c4038080e00101806065c3000b000c190005b168030000925c140003802007000040509d0fc380a4b00184a1081400c110480603c030000d03c0600008) witnessBook_valid (by decide)
private theorem r64_17_14 : RowBound 64 17 14 17 :=
  rowBound_of_block (width := 10) (data := 0x300600c080240810803034191580c00c060200001806128003341203c00030b00180001806018000180601800018060180001806) witnessBook_valid (by decide)
private theorem top64_17 : TopBound 64 17 18 := singleTop (joinRows r64_17_0 (joinRows r64_17_7 r64_17_14))
private theorem r64_18_0 : RowBound 64 18 0 7 :=
  rowBound_of_block (width := 10) (data := 0xd0080600c08034000180d018060180d00003) witnessBook_valid (by decide)
private theorem r64_18_7 : RowBound 64 18 7 14 :=
  rowBound_of_block (width := 10) (data := 0xd0000d0340d0000d018060000d034030502605c260080d01812034030980007803128002444a00c000980d09815035680100d0502e00038034b00000d12c910500d010870341700c001441c03400) witnessBook_valid (by decide)
private theorem r64_18_14 : RowBound 64 18 14 18 :=
  rowBound_of_block (width := 10) (data := 0xc000180d02000054b00500000c0d03c000340303406018030340d0340d00c0d0340d0180303406000061282e000040700f0003d018060000d008510104b06891018060081c03412) witnessBook_valid (by decide)
private theorem top64_18 : TopBound 64 18 19 := singleTop (joinRows r64_18_0 (joinRows r64_18_7 r64_18_14))
private theorem r64_19_0 : RowBound 64 19 0 6 :=
  rowBound_of_block (width := 10) (data := 0x2806000040200d0100804400) witnessBook_valid (by decide)
private theorem r64_19_6 : RowBound 64 19 6 12 :=
  rowBound_of_block (width := 10) (data := 0x142c01e0785125c4e144b0144000500d0500003414050007149e0002c3084b0004b194980c89421c870c814034012980d05c000480603c00) witnessBook_valid (by decide)
private theorem r64_19_12 : RowBound 64 19 12 18 :=
  rowBound_of_block (width := 10) (data := 0x110480003c0e25c002c0b00500004412018000380a018060119f0503a1440d0459f02806018040200d0044a0344b6e0040480a00408034040001128c140003215406000082a008000151440012dc6034000180d020000550b0343207801038040101105432) witnessBook_valid (by decide)
private theorem r64_19_18 : RowBound 64 19 18 19 :=
  rowBound_of_block (width := 10) (data := 0x34045440005c51034000c875050000101c03400) witnessBook_valid (by decide)
private theorem top64_19 : TopBound 64 19 20 := singleTop (joinRows (joinRows r64_19_0 r64_19_6) (joinRows r64_19_12 r64_19_18))
private theorem r64_20_0 : RowBound 64 20 0 6 :=
  rowBound_of_block (width := 10) (data := 0x4e5c7664010640d6645d21c56) witnessBook_valid (by decide)
private theorem r64_20_6 : RowBound 64 20 6 12 :=
  rowBound_of_block (width := 10) (data := 0x2e0781e0058e3d09b06cb00a42e050ca0084e17087358140a41a358011b0520a41a0640972052064c82685d034600040d164436380600864) witnessBook_valid (by decide)
private theorem r64_20_12 : RowBound 64 20 12 18 :=
  rowBound_of_block (width := 10) (data := 0x1924c060041946c2e0a4870643800452018bd21dcb15c52268297241a0640d190582d199705ca10c0d664010b9c9128b42d0432d001034a117464704026e85215c06659991900215c191482e00423034d61480d06438004260501e064265f84a0648634c98) witnessBook_valid (by decide)
private theorem r64_20_18 : RowBound 64 20 18 20 :=
  rowBound_of_block (width := 10) (data := 0x9f46dc10058e148c762c14724980058e19dca21c872605d034c10080d1481b47cb0149970080d5a05203487) witnessBook_valid (by decide)
private theorem top64_20 : TopBound 64 20 21 := singleTop (joinRows (joinRows r64_20_0 r64_20_6) (joinRows r64_20_12 r64_20_18))
private theorem r64_21_0 : RowBound 64 21 0 6 :=
  rowBound_of_block (width := 10) (data := 0x200c0e00d0200d004000500d) witnessBook_valid (by decide)
private theorem r64_21_6 : RowBound 64 21 6 12 :=
  rowBound_of_block (width := 10) (data := 0x781407800264190f40005038050001c83d0c8000e014050ca658ca004380e01400c140500d0500303400034c400c000500801c0001014) witnessBook_valid (by decide)
private theorem r64_21_12 : RowBound 64 21 12 18 :=
  rowBound_of_block (width := 10) (data := 0x801c0600c01064380e003054380200100c0405008030d1034450e0cd0500d0201f0200c0e00d0000d051cc000460344b000081dc080001405c140001e11414000060300800017050030641e0781400c041dc0d05c03034140500100c140500d0500303401) witnessBook_valid (by decide)
private theorem r64_21_18 : RowBound 64 21 18 21 :=
  rowBound_of_block (width := 10) (data := 0x505d0046446c5d0641446cd600414174d673419174380040005014034000500d0500005014034000500d0500003403034000100d00c002fc38034000540d2000000c14) witnessBook_valid (by decide)
private theorem top64_21 : TopBound 64 21 22 := singleTop (joinRows (joinRows r64_21_0 r64_21_6) (joinRows r64_21_12 r64_21_18))
private theorem r64_22_0 : RowBound 64 22 0 5 :=
  rowBound_of_block (width := 10) (data := 0x1d002148190001c) witnessBook_valid (by decide)
private theorem r64_22_5 : RowBound 64 22 5 10 :=
  rowBound_of_block (width := 10) (data := 0x6c001481a328000fc1c1380310c4e2683100d1c000a812c0d00043148030e0613d4000e196) witnessBook_valid (by decide)
private theorem r64_22_10 : RowBound 64 22 10 15 :=
  rowBound_of_block (width := 10) (data := 0x1c0981e0784510c4b01857138981dc1c738000781e1380000c4e034004cc03064020781e1857e09861098022181e000030781e0001e00c1e000f1050a2398770082661414) witnessBook_valid (by decide)
private theorem r64_22_15 : RowBound 64 22 15 20 :=
  rowBound_of_block (width := 10) (data := 0x3140021c4b12c003881e0500026067278001d04b12c003f8036904a0340200c262c09a27803034027380d00d1b000060e0450004e0fc310006910cfa000f546cf51d0030981e098cd00c0d1714a1d003518ad10c001141e114003184b2d00028cb403400) witnessBook_valid (by decide)
private theorem r64_22_20 : RowBound 64 22 20 22 :=
  rowBound_of_block (width := 10) (data := 0x19000030e1460002600c1400032658030012217462000190518e008386e87715c522181e0081a721ca1759614819009ba) witnessBook_valid (by decide)
private theorem top64_22 : TopBound 64 22 23 := singleTop (joinRows (joinRows r64_22_0 r64_22_5) (joinRows r64_22_10 (joinRows r64_22_15 r64_22_20)))
private theorem r64_23_0 : RowBound 64 23 0 5 :=
  rowBound_of_block (width := 10) (data := 0x40d73c1414800) witnessBook_valid (by decide)
private theorem r64_23_5 : RowBound 64 23 5 10 :=
  rowBound_of_block (width := 10) (data := 0x5ec1b00029328ca0006c05c0e010040441514803034060480d00c000180600c0002c0f00040) witnessBook_valid (by decide)
private theorem r64_23_10 : RowBound 64 23 10 15 :=
  rowBound_of_block (width := 10) (data := 0x781e0500004412018000381a050000781e0001e0540d000040341400052004140781e07c030781e0041e00c140781e00c4307801078030780003414050000501403400) witnessBook_valid (by decide)
private theorem r64_23_15 : RowBound 64 23 15 20 :=
  rowBound_of_block (width := 10) (data := 0x5c0e01004044150041e034510c8170380400411055d10000d018120001e078140001726408000060480d00003018002801e00c001440e02000020060180000c0b03c0400c1e03426010030203502c0f00c700380d07843051d0010060180b10c0e03471) witnessBook_valid (by decide)
private theorem r64_23_20 : RowBound 64 23 20 23 :=
  rowBound_of_block (width := 10) (data := 0x52750610000310c260001e00c140004344803001d310031000140340000c0d0500003403050000500d00c00034140500005001268521c04348823078010506c149ca02539448017489a) witnessBook_valid (by decide)
private theorem top64_23 : TopBound 64 23 24 := singleTop (joinRows (joinRows r64_23_0 r64_23_5) (joinRows r64_23_10 (joinRows r64_23_15 r64_23_20)))

theorem span64_16 : TopBound 64 16 24 := (joinTops (joinTops (joinTops top64_16 top64_17) (joinTops top64_18 top64_19)) (joinTops (joinTops top64_20 top64_21) (joinTops top64_22 top64_23)))

end CoverFive.Finite
