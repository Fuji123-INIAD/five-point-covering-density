import CoverFive.R2PeriodicPilot
import CoverFive.R2PrimeCore
import CoverFive.R2Physical.D35
import CoverFive.R2Physical.D36
import CoverFive.R2Physical.D38
import CoverFive.R2Physical.D39
import CoverFive.R2Physical.D40
import CoverFive.R2Physical.D42
import CoverFive.R2Physical.D44
import CoverFive.R2Physical.D45
import CoverFive.R2Physical.D46
import CoverFive.R2Physical.D48
import CoverFive.R2Physical.D49
import CoverFive.R2Physical.D50
import CoverFive.R2Physical.D51
import CoverFive.R2Physical.D52
import CoverFive.R2Physical.D54
import CoverFive.R2Physical.D55
import CoverFive.R2Physical.D56
import CoverFive.R2Physical.D57
import CoverFive.R2Physical.D58
import CoverFive.R2Physical.D60
import CoverFive.R2Physical.D62
import CoverFive.R2Physical.D63
import CoverFive.R2Physical.D65
import CoverFive.R2Physical.D66
import CoverFive.R2Physical.D68
import CoverFive.R2Physical.D69
import CoverFive.R2Physical.D70
import CoverFive.R2Physical.D72
import CoverFive.R2Physical.D74
import CoverFive.R2Physical.D75
import CoverFive.R2Physical.D76
import CoverFive.R2Physical.D77
import CoverFive.R2Physical.D78
import CoverFive.R2Physical.D80
import CoverFive.R2Physical.D81
import CoverFive.R2Physical.D82
import CoverFive.R2Physical.D84
import CoverFive.R2Physical.D85
import CoverFive.R2Physical.D86
import CoverFive.R2Physical.D87
import CoverFive.R2Physical.D88
import CoverFive.R2Physical.D90
import CoverFive.R2Physical.D91
import CoverFive.R2Physical.D92
import CoverFive.R2Physical.D93
import CoverFive.R2Physical.D94
import CoverFive.R2Physical.D95
import CoverFive.R2Physical.D96
import CoverFive.R2Physical.D98
import CoverFive.R2Physical.D99
import CoverFive.R2Physical.D100

namespace CoverFive.R2Physical

private def entries : List R2Prime.Entry := [
  ⟨33, fun S => @CoverFive.Finite.R2Periodic.full33 S⟩,
  ⟨34, fun S => @CoverFive.Finite.R2Periodic.full34 S⟩,
  ⟨35, fun S => @CoverFive.Finite.R2Periodic.full35 S⟩,
  ⟨36, fun S => @CoverFive.Finite.R2Periodic.full36 S⟩,
  ⟨38, fun S => @CoverFive.Finite.R2Periodic.full38 S⟩,
  ⟨39, fun S => @CoverFive.Finite.R2Periodic.full39 S⟩,
  ⟨40, fun S => @CoverFive.Finite.R2Periodic.full40 S⟩,
  ⟨42, fun S => @CoverFive.Finite.R2Periodic.full42 S⟩,
  ⟨44, fun S => @CoverFive.Finite.R2Periodic.full44 S⟩,
  ⟨45, fun S => @CoverFive.Finite.R2Periodic.full45 S⟩,
  ⟨46, fun S => @CoverFive.Finite.R2Periodic.full46 S⟩,
  ⟨48, fun S => @CoverFive.Finite.R2Periodic.full48 S⟩,
  ⟨49, fun S => @CoverFive.Finite.R2Periodic.full49 S⟩,
  ⟨50, fun S => @CoverFive.Finite.R2Periodic.full50 S⟩,
  ⟨51, fun S => @CoverFive.Finite.R2Periodic.full51 S⟩,
  ⟨52, fun S => @CoverFive.Finite.R2Periodic.full52 S⟩,
  ⟨54, fun S => @CoverFive.Finite.R2Periodic.full54 S⟩,
  ⟨55, fun S => @CoverFive.Finite.R2Periodic.full55 S⟩,
  ⟨56, fun S => @CoverFive.Finite.R2Periodic.full56 S⟩,
  ⟨57, fun S => @CoverFive.Finite.R2Periodic.full57 S⟩,
  ⟨58, fun S => @CoverFive.Finite.R2Periodic.full58 S⟩,
  ⟨60, fun S => @CoverFive.Finite.R2Periodic.full60 S⟩,
  ⟨62, fun S => @CoverFive.Finite.R2Periodic.full62 S⟩,
  ⟨63, fun S => @CoverFive.Finite.R2Periodic.full63 S⟩,
  ⟨65, fun S => @CoverFive.Finite.R2Periodic.full65 S⟩,
  ⟨66, fun S => @CoverFive.Finite.R2Periodic.full66 S⟩,
  ⟨68, fun S => @CoverFive.Finite.R2Periodic.full68 S⟩,
  ⟨69, fun S => @CoverFive.Finite.R2Periodic.full69 S⟩,
  ⟨70, fun S => @CoverFive.Finite.R2Periodic.full70 S⟩,
  ⟨72, fun S => @CoverFive.Finite.R2Periodic.full72 S⟩,
  ⟨74, fun S => @CoverFive.Finite.R2Periodic.full74 S⟩,
  ⟨75, fun S => @CoverFive.Finite.R2Periodic.full75 S⟩,
  ⟨76, fun S => @CoverFive.Finite.R2Periodic.full76 S⟩,
  ⟨77, fun S => @CoverFive.Finite.R2Periodic.full77 S⟩,
  ⟨78, fun S => @CoverFive.Finite.R2Periodic.full78 S⟩,
  ⟨80, fun S => @CoverFive.Finite.R2Periodic.full80 S⟩,
  ⟨81, fun S => @CoverFive.Finite.R2Periodic.full81 S⟩,
  ⟨82, fun S => @CoverFive.Finite.R2Periodic.full82 S⟩,
  ⟨84, fun S => @CoverFive.Finite.R2Periodic.full84 S⟩,
  ⟨85, fun S => @CoverFive.Finite.R2Periodic.full85 S⟩,
  ⟨86, fun S => @CoverFive.Finite.R2Periodic.full86 S⟩,
  ⟨87, fun S => @CoverFive.Finite.R2Periodic.full87 S⟩,
  ⟨88, fun S => @CoverFive.Finite.R2Periodic.full88 S⟩,
  ⟨90, fun S => @CoverFive.Finite.R2Periodic.full90 S⟩,
  ⟨91, fun S => @CoverFive.Finite.R2Periodic.full91 S⟩,
  ⟨92, fun S => @CoverFive.Finite.R2Periodic.full92 S⟩,
  ⟨93, fun S => @CoverFive.Finite.R2Periodic.full93 S⟩,
  ⟨94, fun S => @CoverFive.Finite.R2Periodic.full94 S⟩,
  ⟨95, fun S => @CoverFive.Finite.R2Periodic.full95 S⟩,
  ⟨96, fun S => @CoverFive.Finite.R2Periodic.full96 S⟩,
  ⟨98, fun S => @CoverFive.Finite.R2Periodic.full98 S⟩,
  ⟨99, fun S => @CoverFive.Finite.R2Periodic.full99 S⟩,
  ⟨100, fun S => @CoverFive.Finite.R2Periodic.full100 S⟩]

def diameters : List ℕ := entries.map R2Prime.Entry.diameter

theorem physical_periodic {S : Finite.Shape} (hd : S.d ∈ diameters)
    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) :
    PeriodicBound S.points := R2Prime.fromEntries entries hd ha hab hbc hcd

end CoverFive.R2Physical
