import CoverFive.FiniteRows

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def windowBucket : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x100000000
  | 3 => 0x30000000100000000
  | 4 => 0x7000000030000000100000000
  | 5 => 0xf00000007000000030000000100000000
  | 6 => 0x1f0000000f00000007000000030000000100000000
  | 7 => 0x3f0000001f0000000f00000007000000030000000100000000
  | 8 => 0x7f0000003f0000001f0000000f00000007000000030000000100000000
  | 9 => 0xff0000007f0000003f0000001f0000000f00000007000000030000000100000000
  | 10 => 0x1ff000000ff0000007f0000003f0000001f0000000f00000007000000030000000100000000
  | 11 => 0x3fe000001fe000000fe0000007e0000003e0000001e0000000e00000006000000020000000000000000
  | 12 => 0x7fe000003ff000001ff000000ff0000007e0000003f0000001e0000000f00000007000000030000000000000000
  | 13 => 0xffe000007fe000003fe000001fe000000fe0000007e0000003e0000001e0000000e00000006000000020000000000000000
  | 14 => 0x1ffe00000fff000007fe000003ff000001fe000000ff0000007f0000003f0000001e0000000f00000006000000030000000000000000
  | 15 => 0x3ffe00001ffe00000fff000007fe000003ff000001ff000000fe0000007e0000003f0000001f0000000e00000007000000020000000000000000
  | 16 => 0x7ffe00003fff00001ffe00000fff000007fe000003ff000001fe000000ff0000007e0000003f0000001e0000000f00000006000000030000000000000000
  | 17 => 0xfffe00007ffe00003ffe00001ffe00000ffe000007fe000003fe000001fe000000fe0000007e0000003e0000001e0000000e00000006000000020000000000000000
  | 18 => 0x1fffe0000ffff00007fff00003fff00001ffe00000fff000007fe000003ff000001ff000000ff0000007e0000003f0000001e0000000f00000007000000030000000000000000
  | 19 => 0x3fffe0001fffe0000fffe00007ffe00003ffe00001ffe00000ffe000007fe000003fe000001fe000000fe0000007e0000003e0000001e0000000e00000006000000020000000000000000
  | 20 => 0x7fffe0003ffff0001fffe0000ffff00007fff00003fff00001ffe00000fff000007fe000003ff000001fe000000ff0000007e0000003f0000001f0000000f00000006000000030000000000000000
  | 21 => 0xffffe0007fffe0003ffff0001fffe0000fffe00007fff00003fff00001ffe00000fff000007fe000003fe000001ff000000fe0000007f0000003f0000001e0000000e00000007000000020000000000000000
  | 22 => 0xff7fe000ff7fe0006f7fe0003f5fe0001e7fe0000f7fe000076fe0000377e000017ee000007fe00000001000003de000001fe000000fe0000007e000000360000001e0000000e00000006000000000000000000000000
  | 23 => 0x1ff7fe0017fffe000dfbfe00077ffe0003ddfe0001f7fe0000fcfe00007f7e00003f5e00001ff600000fbc000007fe000003de000001fe000000ee0000007e000000360000001e0000000a00000006000000000000000000000000
  | 24 => 0x3feffe003ff7fe001fffff000fffff0007affe0003ffff0001ebfe0000ffff00007fff00003f7e00000ffa0000075d000007fe000003de000001ff000000ff0000007e0000003f0000001e0000000f00000007000000000000000000000000
  | 25 => 0x7feffe005ffffe0037f7fe001dfffe000fffff0007dffe0003f5fe0001fdfe0000fe7e00007fff00003f7600001ffc00000fbe000007fe000003ff000001fe000000ee0000007e000000360000001f0000000a00000006000000000000000000000000
  | 26 => 0xffdffe00ffdffe006fdffe003fd7fe001edffe000fdffe0007cffe0003ddfe0001defe0000dffe00005fee00001f7e0000000100000ffe000007fe000003de000001fe000000fe0000007e000000360000001e0000000e00000006000000000000000000000000
  | 27 => 0x1ffdffe017ffffe00ffffff0077fffe003df7fe001fffff000fdbfe0007f7fe0003ffff0001ff7e0000fede00007fff00003f7c00001ffe00000fff000007fe000003de000001ff000000ee0000007e0000003f0000001e0000000a00000007000000000000000000000000
  | 28 => 0x3ffbffe03ffdffe01bfbffe00ffffff007bbffe003ff7fe001fffff000fffff0007bbfe0003fdfe0001bfbe0000ffff00003ffa000015d500001ffe00000fff000007fe000003de000001fe000000ff0000007f000000360000001e0000000f00000006000000000000000000000000
  | 29 => 0x7ffbffe05fffffe037fdffe01dffffe00f7effe007dfffe003f77fe001fdffe000ff3fe0007fdfe0003fd7e0001ffde0000fef600007ffc00003f7e00001ffe00000fbe000007fe000003de000001fe000000ee0000007e000000360000001e0000000a00000006000000000000000000000000
  | 30 => 0xfff7ffe0fff7ffe07ffffff03ff5ffe01ffffff00ffffff007e7ffe003f77fe001fffff000fffff00077efe0003ffff00017fee00007ffe0000166900003f7e00001ffe00000fff000007fe000003ff000001ff000000fe0000007e0000003f0000001f0000000e00000007000000000000000000000000
  | 31 => 0x1fff7ffe17fffffe0dffbffe077ffffe03dfdffe01f7fffe00fdeffe007f7ffe003fd7fe001ff7fe000ff9fe0007ff7e0003fdde0001fff60000fefc00007ffe00003f7e00001ffe00000fbe000007fe000003de000001fe000000ee0000007e000000360000001e0000000a00000006000000000000000000000000
  | 32 => 0x3ffefffe3fff7ffe1bfefffe0fffffff07befffe03ffdffe01fafffe00ffffff007ebffe003ff7fe001efbfe000fffff0006ffbe0003fdfe0000fffa0000555500007ffe00003f7e00001ffe00000fff000007fe000003de000001fe000000ff0000007e000000360000001e0000000f00000006000000000000000000000000
  | _ => 0

private def windowRead (h y : ℕ) : ℕ := (windowBucket h >>> (32*y)) % 2^32

private def rowsChecked (h : ℕ) : Bool :=
  (List.range h).all fun y => windowRead h y == failedRow h y

private theorem rowCheck0 : rowsChecked 0 = true := by decide
private theorem rowCheck1 : rowsChecked 1 = true := by decide
private theorem rowCheck2 : rowsChecked 2 = true := by decide
private theorem rowCheck3 : rowsChecked 3 = true := by decide
private theorem rowCheck4 : rowsChecked 4 = true := by decide
private theorem rowCheck5 : rowsChecked 5 = true := by decide
private theorem rowCheck6 : rowsChecked 6 = true := by decide
private theorem rowCheck7 : rowsChecked 7 = true := by decide
private theorem rowCheck8 : rowsChecked 8 = true := by decide
private theorem rowCheck9 : rowsChecked 9 = true := by decide
private theorem rowCheck10 : rowsChecked 10 = true := by decide
private theorem rowCheck11 : rowsChecked 11 = true := by decide
private theorem rowCheck12 : rowsChecked 12 = true := by decide
private theorem rowCheck13 : rowsChecked 13 = true := by decide
private theorem rowCheck14 : rowsChecked 14 = true := by decide
private theorem rowCheck15 : rowsChecked 15 = true := by decide
private theorem rowCheck16 : rowsChecked 16 = true := by decide
private theorem rowCheck17 : rowsChecked 17 = true := by decide
private theorem rowCheck18 : rowsChecked 18 = true := by decide
private theorem rowCheck19 : rowsChecked 19 = true := by decide
private theorem rowCheck20 : rowsChecked 20 = true := by decide
private theorem rowCheck21 : rowsChecked 21 = true := by decide
private theorem rowCheck22 : rowsChecked 22 = true := by decide
private theorem rowCheck23 : rowsChecked 23 = true := by decide
private theorem rowCheck24 : rowsChecked 24 = true := by decide
private theorem rowCheck25 : rowsChecked 25 = true := by decide
private theorem rowCheck26 : rowsChecked 26 = true := by decide
private theorem rowCheck27 : rowsChecked 27 = true := by decide
private theorem rowCheck28 : rowsChecked 28 = true := by decide
private theorem rowCheck29 : rowsChecked 29 = true := by decide
private theorem rowCheck30 : rowsChecked 30 = true := by decide
private theorem rowCheck31 : rowsChecked 31 = true := by decide
private theorem rowCheck32 : rowsChecked 32 = true := by decide

private theorem checkedHeight {h : ℕ} (hh : h≤32) : rowsChecked h = true := by
  interval_cases h
  · exact rowCheck0
  · exact rowCheck1
  · exact rowCheck2
  · exact rowCheck3
  · exact rowCheck4
  · exact rowCheck5
  · exact rowCheck6
  · exact rowCheck7
  · exact rowCheck8
  · exact rowCheck9
  · exact rowCheck10
  · exact rowCheck11
  · exact rowCheck12
  · exact rowCheck13
  · exact rowCheck14
  · exact rowCheck15
  · exact rowCheck16
  · exact rowCheck17
  · exact rowCheck18
  · exact rowCheck19
  · exact rowCheck20
  · exact rowCheck21
  · exact rowCheck22
  · exact rowCheck23
  · exact rowCheck24
  · exact rowCheck25
  · exact rowCheck26
  · exact rowCheck27
  · exact rowCheck28
  · exact rowCheck29
  · exact rowCheck30
  · exact rowCheck31
  · exact rowCheck32

private theorem windowCache_correct {h y : ℕ} (hh : h≤32) (hy : y<h) :
    windowRead h y = failedRow h y := by
  exact beq_iff_eq.mp (List.all_eq_true.mp (checkedHeight hh) y (List.mem_range.mpr hy))

def windowRow (h y : ℕ) : ℕ :=
  if h≤32 ∧ y<h then windowRead h y else failedRow h y

theorem windowRow_eq : windowRow = failedRow := by
  funext h y
  unfold windowRow
  split
  next hk => exact windowCache_correct hk.1 hk.2
  next => rfl

end CoverFive.Finite
