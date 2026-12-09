import CoverFive.R2PackedPhysical.D33
import CoverFive.R2PackedPhysical.D34
import CoverFive.R2PackedPhysical.D35
import CoverFive.R2PackedPhysical.D36
import CoverFive.R2PackedPhysical.D38
import CoverFive.R2PackedPhysical.D39
import CoverFive.R2PackedPhysical.D40
import CoverFive.R2PackedPhysical.D42
import CoverFive.R2PackedPhysical.D44
import CoverFive.R2PackedPhysical.D45
import CoverFive.R2PackedPhysical.D46
import CoverFive.R2PackedPhysical.D48
import CoverFive.R2PackedPhysical.D49
import CoverFive.R2PackedPhysical.D50
import CoverFive.R2PackedPhysical.D51
import CoverFive.R2PackedPhysical.D52
import CoverFive.R2PackedPhysical.D54
import CoverFive.R2PackedPhysical.D55
import CoverFive.R2PackedPhysical.D56
import CoverFive.R2PackedPhysical.D57
import CoverFive.R2PackedPhysical.D58
import CoverFive.R2PackedPhysical.D60
import CoverFive.R2PackedPhysical.D62
import CoverFive.R2PackedPhysical.D63
import CoverFive.R2PackedPhysical.D65
import CoverFive.R2PackedPhysical.D66
import CoverFive.R2PackedPhysical.D68
import CoverFive.R2PackedPhysical.D69
import CoverFive.R2PackedPhysical.D70
import CoverFive.R2PackedPhysical.D72
import CoverFive.R2PackedPhysical.D74
import CoverFive.R2PackedPhysical.D75
import CoverFive.R2PackedPhysical.D76
import CoverFive.R2PackedPhysical.D77
import CoverFive.R2PackedPhysical.D78
import CoverFive.R2PackedPhysical.D80
import CoverFive.R2PackedPhysical.D81
import CoverFive.R2PackedPhysical.D82
import CoverFive.R2PackedPhysical.D84
import CoverFive.R2PackedPhysical.D85
import CoverFive.R2PackedPhysical.D86
import CoverFive.R2PackedPhysical.D87
import CoverFive.R2PackedPhysical.D88
import CoverFive.R2PackedPhysical.D90
import CoverFive.R2PackedPhysical.D91
import CoverFive.R2PackedPhysical.D92
import CoverFive.R2PackedPhysical.D93
import CoverFive.R2PackedPhysical.D94
import CoverFive.R2PackedPhysical.D95
import CoverFive.R2PackedPhysical.D96
import CoverFive.R2PackedPhysical.D98
import CoverFive.R2PackedPhysical.D99
import CoverFive.R2PackedPhysical.D100
import CoverFive.R2PrimeCore

namespace CoverFive.R2PackedBand

private def entries : List R2Prime.Entry := [
  ⟨33, fun S => @CoverFive.Finite.R2Periodic.Packed.full33 S⟩,
  ⟨34, fun S => @CoverFive.Finite.R2Periodic.Packed.full34 S⟩,
  ⟨35, fun S => @CoverFive.Finite.R2Periodic.Packed.full35 S⟩,
  ⟨36, fun S => @CoverFive.Finite.R2Periodic.Packed.full36 S⟩,
  ⟨38, fun S => @CoverFive.Finite.R2Periodic.Packed.full38 S⟩,
  ⟨39, fun S => @CoverFive.Finite.R2Periodic.Packed.full39 S⟩,
  ⟨40, fun S => @CoverFive.Finite.R2Periodic.Packed.full40 S⟩,
  ⟨42, fun S => @CoverFive.Finite.R2Periodic.Packed.full42 S⟩,
  ⟨44, fun S => @CoverFive.Finite.R2Periodic.Packed.full44 S⟩,
  ⟨45, fun S => @CoverFive.Finite.R2Periodic.Packed.full45 S⟩,
  ⟨46, fun S => @CoverFive.Finite.R2Periodic.Packed.full46 S⟩,
  ⟨48, fun S => @CoverFive.Finite.R2Periodic.Packed.full48 S⟩,
  ⟨49, fun S => @CoverFive.Finite.R2Periodic.Packed.full49 S⟩,
  ⟨50, fun S => @CoverFive.Finite.R2Periodic.Packed.full50 S⟩,
  ⟨51, fun S => @CoverFive.Finite.R2Periodic.Packed.full51 S⟩,
  ⟨52, fun S => @CoverFive.Finite.R2Periodic.Packed.full52 S⟩,
  ⟨54, fun S => @CoverFive.Finite.R2Periodic.Packed.full54 S⟩,
  ⟨55, fun S => @CoverFive.Finite.R2Periodic.Packed.full55 S⟩,
  ⟨56, fun S => @CoverFive.Finite.R2Periodic.Packed.full56 S⟩,
  ⟨57, fun S => @CoverFive.Finite.R2Periodic.Packed.full57 S⟩,
  ⟨58, fun S => @CoverFive.Finite.R2Periodic.Packed.full58 S⟩,
  ⟨60, fun S => @CoverFive.Finite.R2Periodic.Packed.full60 S⟩,
  ⟨62, fun S => @CoverFive.Finite.R2Periodic.Packed.full62 S⟩,
  ⟨63, fun S => @CoverFive.Finite.R2Periodic.Packed.full63 S⟩,
  ⟨65, fun S => @CoverFive.Finite.R2Periodic.Packed.full65 S⟩,
  ⟨66, fun S => @CoverFive.Finite.R2Periodic.Packed.full66 S⟩,
  ⟨68, fun S => @CoverFive.Finite.R2Periodic.Packed.full68 S⟩,
  ⟨69, fun S => @CoverFive.Finite.R2Periodic.Packed.full69 S⟩,
  ⟨70, fun S => @CoverFive.Finite.R2Periodic.Packed.full70 S⟩,
  ⟨72, fun S => @CoverFive.Finite.R2Periodic.Packed.full72 S⟩,
  ⟨74, fun S => @CoverFive.Finite.R2Periodic.Packed.full74 S⟩,
  ⟨75, fun S => @CoverFive.Finite.R2Periodic.Packed.full75 S⟩,
  ⟨76, fun S => @CoverFive.Finite.R2Periodic.Packed.full76 S⟩,
  ⟨77, fun S => @CoverFive.Finite.R2Periodic.Packed.full77 S⟩,
  ⟨78, fun S => @CoverFive.Finite.R2Periodic.Packed.full78 S⟩,
  ⟨80, fun S => @CoverFive.Finite.R2Periodic.Packed.full80 S⟩,
  ⟨81, fun S => @CoverFive.Finite.R2Periodic.Packed.full81 S⟩,
  ⟨82, fun S => @CoverFive.Finite.R2Periodic.Packed.full82 S⟩,
  ⟨84, fun S => @CoverFive.Finite.R2Periodic.Packed.full84 S⟩,
  ⟨85, fun S => @CoverFive.Finite.R2Periodic.Packed.full85 S⟩,
  ⟨86, fun S => @CoverFive.Finite.R2Periodic.Packed.full86 S⟩,
  ⟨87, fun S => @CoverFive.Finite.R2Periodic.Packed.full87 S⟩,
  ⟨88, fun S => @CoverFive.Finite.R2Periodic.Packed.full88 S⟩,
  ⟨90, fun S => @CoverFive.Finite.R2Periodic.Packed.full90 S⟩,
  ⟨91, fun S => @CoverFive.Finite.R2Periodic.Packed.full91 S⟩,
  ⟨92, fun S => @CoverFive.Finite.R2Periodic.Packed.full92 S⟩,
  ⟨93, fun S => @CoverFive.Finite.R2Periodic.Packed.full93 S⟩,
  ⟨94, fun S => @CoverFive.Finite.R2Periodic.Packed.full94 S⟩,
  ⟨95, fun S => @CoverFive.Finite.R2Periodic.Packed.full95 S⟩,
  ⟨96, fun S => @CoverFive.Finite.R2Periodic.Packed.full96 S⟩,
  ⟨98, fun S => @CoverFive.Finite.R2Periodic.Packed.full98 S⟩,
  ⟨99, fun S => @CoverFive.Finite.R2Periodic.Packed.full99 S⟩,
  ⟨100, fun S => @CoverFive.Finite.R2Periodic.Packed.full100 S⟩]

def diameters : List ℕ := entries.map R2Prime.Entry.diameter

theorem packed_periodic {S : Finite.Shape} (hd : S.d ∈ diameters)
    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) :
    PeriodicBound S.points := R2Prime.fromEntries entries hd ha hab hbc hcd

#print axioms packed_periodic
end CoverFive.R2PackedBand
