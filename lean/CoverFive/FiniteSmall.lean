import CoverFive.FiniteSmallBand4
import CoverFive.FiniteSmallBand13
import CoverFive.FiniteSmallBand19
import CoverFive.FiniteSmallBand22

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem smallCheck (d : ℕ) (hl : 4≤d) (hu : d≤24) : TopBound d 0 d := by
  interval_cases d
  · exact span4_0
  · exact span5_0
  · exact span6_0
  · exact span7_0
  · exact span8_0
  · exact span9_0
  · exact span10_0
  · exact span11_0
  · exact span12_0
  · exact span13_0
  · exact span14_0
  · exact span15_0
  · exact span16_0
  · exact span17_0
  · exact span18_0
  · exact span19_0
  · exact span20_0
  · exact span21_0
  · exact span22_0
  · exact span23_0
  · exact span24_0
theorem small_all {S : Shape} (hl : 4≤S.d) (hu : S.d≤24) (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points := ofTopBound (smallCheck S.d hl hu) rfl ha hab hbc hcd

end CoverFive.Finite
