import CoverFive.Finite64Band0
import CoverFive.Finite64Band8
import CoverFive.Finite64Band16
import CoverFive.Finite64Band24
import CoverFive.Finite64Band32
import CoverFive.Finite64Band40
import CoverFive.Finite64Band48
import CoverFive.Finite64Band56

namespace CoverFive.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check64 : TopBound 64 0 64 := (joinTops (joinTops (joinTops span64_0 span64_8) (joinTops span64_16 span64_24)) (joinTops (joinTops span64_32 span64_40) (joinTops span64_48 span64_56)))
theorem all64 {S : Shape} (hd : S.d=64) (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points := ofTopBound check64 hd ha hab hbc hcd

end CoverFive.Finite
