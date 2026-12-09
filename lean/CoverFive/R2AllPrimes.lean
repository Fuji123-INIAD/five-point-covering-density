import CoverFive.R2ThinPrimes
import CoverFive.R2MixedPrimes

namespace CoverFive.R2Prime

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A short interval is closed by actual diameter theorems, or by a proper
divisor ruling out the hypothesis of primality. -/
private def Slice (lo hi : ℕ) : Prop := ∀ S : Finite.Shape,
  lo ≤ S.d → S.d < hi → S.d.Prime → 0 < S.a → S.a < S.b → S.b < S.c → S.c < S.d →
  PeriodicBound S.points

private def factor (data j : ℕ) : ℕ := (data >>> (6*j)) % 64

private theorem checkedSlice {lo hi : ℕ} (entries : List Entry) (data : ℕ)
    (ok : (List.range (hi-lo)).all (fun j =>
      decide (1 < factor data j ∧ factor data j < lo+j ∧ factor data j ∣ lo+j) ||
      decide (lo+j∈entries.map Entry.diameter)) = true) : Slice lo hi := by
  intro S hlo hhi hp ha hab hbc hcd
  have z := List.all_eq_true.mp ok (S.d-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hlo] at z
  simp only [Bool.or_eq_true,decide_eq_true_eq] at z
  rcases z with ⟨h₁,h₂,hd⟩|hm
  · rcases hp.eq_one_or_self_of_dvd _ hd with e|e <;> omega
  · exact fromEntries entries hm ha hab hbc hcd

private theorem join {lo mid hi : ℕ} (left : Slice lo mid) (right : Slice mid hi) :
    Slice lo hi := by
  intro S hlo hhi hp ha hab hbc hcd
  by_cases h : S.d<mid
  · exact left S hlo h hp ha hab hbc hcd
  · exact right S (by omega) hhi hp ha hab hbc hcd

private def entries33 : List Entry := [
  ⟨37, MixedD37.full_diameter⟩,
  ⟨41, MixedD41.full_diameter⟩,
  ⟨43, MixedD43.full_diameter⟩,
  ⟨47, MixedD47.full_diameter⟩,
  ⟨53, MixedD53.full_diameter⟩,
  ⟨59, MixedD59.full_diameter⟩,
  ⟨61, MixedD61.full_diameter⟩,
  ⟨67, MixedD67.full_diameter⟩,
  ⟨71, MixedD71.full_diameter⟩,
  ⟨73, MixedD73.full_diameter⟩,
  ⟨79, MixedD79.full_diameter⟩,
  ⟨83, MixedD83.full_diameter⟩,
  ⟨89, MixedD89.full_diameter⟩]
private theorem b33 : Slice 33 97 :=
  checkedSlice entries33 0x85083087080083085080083080087083080080083080085083080080083085080083087080083080080083080085083 (by decide)

private def entries97 : List Entry := [
  ⟨97, MixedD97.full_diameter⟩,
  ⟨101, MixedD101.full_diameter⟩,
  ⟨103, MixedD103.full_diameter⟩,
  ⟨107, MixedD107.full_diameter⟩,
  ⟨109, MixedD109.full_diameter⟩,
  ⟨113, MixedD113.full_diameter⟩,
  ⟨127, MixedD127.full_diameter⟩,
  ⟨131, MixedD131.full_diameter⟩,
  ⟨137, MixedD137.full_diameter⟩,
  ⟨139, MixedD139.full_diameter⟩,
  ⟨149, MixedD149.full_diameter⟩,
  ⟨151, MixedD151.full_diameter⟩,
  ⟨157, MixedD157.full_diameter⟩]
private theorem b97 : Slice 97 161 :=
  checkedSlice entries97 0x8308008508308008008308508b08308008008308708008308008508308b087083085080083080080083080080083080 (by decide)

private def entries161 : List Entry := [
  ⟨163, MixedD163.full_diameter⟩,
  ⟨167, MixedD167.full_diameter⟩,
  ⟨173, MixedD173.full_diameter⟩,
  ⟨179, MixedD179.full_diameter⟩,
  ⟨181, MixedD181.full_diameter⟩,
  ⟨191, MixedD191.full_diameter⟩,
  ⟨193, MixedD193.full_diameter⟩,
  ⟨197, MixedD197.full_diameter⟩,
  ⟨199, MixedD199.full_diameter⟩,
  ⟨211, MixedD211.full_diameter⟩,
  ⟨223, MixedD223.full_diameter⟩]
private theorem b161 : Slice 161 225 :=
  checkedSlice entries161 0x8008d08308708508308008b08308508708308008008308008008308b08508308008008308508008308d080083080087 (by decide)

private def entries225 : List Entry := [
  ⟨227, MixedD227.full_diameter⟩,
  ⟨229, MixedD229.full_diameter⟩,
  ⟨233, MixedD233.full_diameter⟩,
  ⟨239, MixedD239.full_diameter⟩,
  ⟨241, MixedD241.full_diameter⟩,
  ⟨251, MixedD251.full_diameter⟩,
  ⟨257, MixedD257.full_diameter⟩,
  ⟨263, MixedD263.full_diameter⟩,
  ⟨269, MixedD269.full_diameter⟩,
  ⟨271, MixedD271.full_diameter⟩,
  ⟨277, MixedD277.full_diameter⟩,
  ⟨281, MixedD281.full_diameter⟩,
  ⟨283, MixedD283.full_diameter⟩]
private theorem b225 : Slice 225 289 :=
  checkedSlice entries225 0x8708308008008308008508308008008308508008308708008308b08008308d085083080080083085080083080080083 (by decide)

private def entries289 : List Entry := [
  ⟨293, MixedD293.full_diameter⟩,
  ⟨307, MixedD307.full_diameter⟩,
  ⟨311, fun S => @Finite.RatioBatch.D311.full_diameter S⟩,
  ⟨313, MixedD313.full_diameter⟩,
  ⟨317, MixedD317.full_diameter⟩,
  ⟨331, MixedD331.full_diameter⟩,
  ⟨337, MixedD337.full_diameter⟩,
  ⟨347, MixedD347.full_diameter⟩,
  ⟨349, MixedD349.full_diameter⟩]
private theorem b289 : Slice 289 353 :=
  checkedSlice entries289 0x8308008008308708b08308008508308008708308509108308b08008308008008308008508308708d083085080083091 (by decide)

private def entries353 : List Entry := [
  ⟨353, MixedD353.full_diameter⟩,
  ⟨359, MixedD359.full_diameter⟩,
  ⟨367, MixedD367.full_diameter⟩,
  ⟨373, MixedD373.full_diameter⟩,
  ⟨379, MixedD379.full_diameter⟩,
  ⟨383, MixedD383.full_diameter⟩,
  ⟨389, MixedD389.full_diameter⟩,
  ⟨397, fun S => @Finite.RatioBatch.D397.full_diameter S⟩,
  ⟨401, MixedD401.full_diameter⟩,
  ⟨409, MixedD409.full_diameter⟩]
private theorem b353 : Slice 353 417 :=
  checkedSlice entries353 0x8508708308008b08308d08008308008508309108008308508008308008d083080087083080085083093080083085080 (by decide)

private def entries417 : List Entry := [
  ⟨419, MixedD419.full_diameter⟩,
  ⟨421, MixedD421.full_diameter⟩,
  ⟨431, fun S => @Finite.RatioBatch.D431.full_diameter S⟩,
  ⟨433, MixedD433.full_diameter⟩,
  ⟨439, fun S => @Finite.RatioBatch.D439.full_diameter S⟩,
  ⟨443, MixedD443.full_diameter⟩,
  ⟨449, MixedD449.full_diameter⟩,
  ⟨457, MixedD457.full_diameter⟩,
  ⟨461, fun S => @Finite.RatioBatch.D461.full_diameter S⟩,
  ⟨463, fun S => @Finite.RatioBatch.D463.full_diameter S⟩,
  ⟨467, fun S => @Finite.RatioBatch.D467.full_diameter S⟩,
  ⟨479, fun S => @Finite.RatioBatch.D479.full_diameter S⟩]
private theorem b417 : Slice 417 481 :=
  checkedSlice entries417 0x8008308508b08308708008308008008308008508308b080083085080083080093083080080083087085083080080083 (by decide)

private def entries481 : List Entry := [
  ⟨487, MixedD487.full_diameter⟩,
  ⟨491, MixedD491.full_diameter⟩,
  ⟨499, MixedD499.full_diameter⟩,
  ⟨503, MixedD503.full_diameter⟩,
  ⟨509, fun S => @Finite.RatioBatch.D509.full_diameter S⟩,
  ⟨521, MixedD521.full_diameter⟩,
  ⟨523, fun S => @Finite.RatioBatch.D523.full_diameter S⟩,
  ⟨541, MixedD541.full_diameter⟩]
private theorem b481 : Slice 481 545 :=
  checkedSlice entries481 0x8308008708308508d08309709108308008008308b08508308708008308508008308008708309108008308008508308d (by decide)

private def entries545 : List Entry := [
  ⟨547, fun S => @Finite.RatioBatch.D547.full_diameter S⟩,
  ⟨557, fun S => @Finite.RatioBatch.D557.full_diameter S⟩,
  ⟨563, MixedD563.full_diameter⟩,
  ⟨569, MixedD569.full_diameter⟩,
  ⟨571, MixedD571.full_diameter⟩,
  ⟨577, MixedD577.full_diameter⟩,
  ⟨587, fun S => @Finite.RatioBatch.D587.full_diameter S⟩,
  ⟨593, fun S => @Finite.RatioBatch.D593.full_diameter S⟩,
  ⟨599, fun S => @Finite.RatioBatch.D599.full_diameter S⟩,
  ⟨601, MixedD601.full_diameter⟩,
  ⟨607, fun S => @Finite.RatioBatch.D607.full_diameter S⟩]
private theorem b545 : Slice 545 609 :=
  checkedSlice entries545 0x8008508308008008308508008309308008308b08708308008508308008008308508008308d080083087093083080085 (by decide)

private def entries609 : List Entry := [
  ⟨613, fun S => @Finite.RatioBatch.D613.full_diameter S⟩,
  ⟨617, fun S => @Finite.RatioBatch.D617.full_diameter S⟩,
  ⟨619, fun S => @Finite.RatioBatch.D619.full_diameter S⟩,
  ⟨631, MixedD631.full_diameter⟩,
  ⟨641, MixedD641.full_diameter⟩,
  ⟨643, MixedD643.full_diameter⟩,
  ⟨647, fun S => @Finite.RatioBatch.D647.full_diameter S⟩,
  ⟨653, fun S => @Finite.RatioBatch.D653.full_diameter S⟩,
  ⟨659, fun S => @Finite.RatioBatch.D659.full_diameter S⟩,
  ⟨661, fun S => @Finite.RatioBatch.D661.full_diameter S⟩]
private theorem b609 : Slice 609 673 :=
  checkedSlice entries609 0x8b08309708508308008008308508008308b08008308008008308708508308009108308508708308008008308008d083 (by decide)

private def entries673 : List Entry := [
  ⟨673, fun S => @Finite.RatioBatch.D673.full_diameter S⟩,
  ⟨677, fun S => @Finite.RatioBatch.D677.full_diameter S⟩,
  ⟨683, fun S => @Finite.RatioBatch.D683.full_diameter S⟩,
  ⟨691, fun S => @Finite.RatioBatch.D691.full_diameter S⟩,
  ⟨701, MixedD701.full_diameter⟩,
  ⟨709, fun S => @Finite.RatioBatch.D709.full_diameter S⟩,
  ⟨719, fun S => @Finite.RatioBatch.D719.full_diameter S⟩,
  ⟨727, fun S => @Finite.RatioBatch.D727.full_diameter S⟩,
  ⟨733, MixedD733.full_diameter⟩]
private theorem b673 : Slice 673 737 :=
  checkedSlice entries673 0x8308009108308008508308708008308509708308008708309308008309108508308008d083085080083087080083080 (by decide)

private def entries737 : List Entry := [
  ⟨739, fun S => @Finite.RatioBatch.D739.full_diameter S⟩,
  ⟨743, fun S => @Finite.RatioBatch.D743.full_diameter S⟩,
  ⟨751, fun S => @Finite.RatioBatch.D751.full_diameter S⟩,
  ⟨757, fun S => @Finite.RatioBatch.D757.full_diameter S⟩,
  ⟨761, fun S => @Finite.RatioBatch.D761.full_diameter S⟩,
  ⟨769, fun S => @Finite.RatioBatch.D769.full_diameter S⟩,
  ⟨773, fun S => @Finite.RatioBatch.D773.full_diameter S⟩,
  ⟨787, fun S => @Finite.RatioBatch.D787.full_diameter S⟩,
  ⟨797, fun S => @Finite.RatioBatch.D797.full_diameter S⟩]
private theorem b737 : Slice 737 801 :=
  checkedSlice entries737 0x9108008308d08708308008508308b09308308508008308008d08308708008308008508308008708308508008308008b (by decide)

private def entries801 : List Entry := [
  ⟨809, fun S => @Finite.RatioBatch.D809.full_diameter S⟩,
  ⟨811, MixedD811.full_diameter⟩,
  ⟨821, fun S => @Finite.RatioBatch.D821.full_diameter S⟩,
  ⟨823, fun S => @Finite.RatioBatch.D823.full_diameter S⟩,
  ⟨827, fun S => @Finite.RatioBatch.D827.full_diameter S⟩,
  ⟨829, fun S => @Finite.RatioBatch.D829.full_diameter S⟩,
  ⟨839, fun S => @Finite.RatioBatch.D839.full_diameter S⟩,
  ⟨853, fun S => @Finite.RatioBatch.D853.full_diameter S⟩,
  ⟨857, fun S => @Finite.RatioBatch.D857.full_diameter S⟩,
  ⟨859, fun S => @Finite.RatioBatch.D859.full_diameter S⟩,
  ⟨863, fun S => @Finite.RatioBatch.D863.full_diameter S⟩]
private theorem b801 : Slice 801 865 :=
  checkedSlice entries801 0x8008308008008308009708308708508309d08008308508708308008008308008008309308508308008008308508b083 (by decide)

private def entries865 : List Entry := [
  ⟨877, fun S => @Finite.RatioBatch.D877.full_diameter S⟩,
  ⟨881, fun S => @Finite.RatioBatch.D881.full_diameter S⟩,
  ⟨883, fun S => @Finite.RatioBatch.D883.full_diameter S⟩,
  ⟨887, fun S => @Finite.RatioBatch.D887.full_diameter S⟩,
  ⟨907, fun S => @Finite.RatioBatch.D907.full_diameter S⟩,
  ⟨911, fun S => @Finite.RatioBatch.D911.full_diameter S⟩,
  ⟨919, fun S => @Finite.RatioBatch.D919.full_diameter S⟩]
private theorem b865 : Slice 865 929 :=
  checkedSlice entries865 0x8308508d08308008708308b08008308008508309109d08308509308308708008308008008308008508308d08b083085 (by decide)

private def entries929 : List Entry := [
  ⟨929, fun S => @Finite.RatioBatch.D929.full_diameter S⟩,
  ⟨937, fun S => @Finite.RatioBatch.D937.full_diameter S⟩,
  ⟨941, fun S => @Finite.RatioBatch.D941.full_diameter S⟩,
  ⟨947, fun S => @Finite.RatioBatch.D947.full_diameter S⟩,
  ⟨953, fun S => @Finite.RatioBatch.D953.full_diameter S⟩,
  ⟨967, fun S => @Finite.RatioBatch.D967.full_diameter S⟩,
  ⟨971, fun S => @Finite.RatioBatch.D971.full_diameter S⟩,
  ⟨977, fun S => @Finite.RatioBatch.D977.full_diameter S⟩,
  ⟨983, fun S => @Finite.RatioBatch.D983.full_diameter S⟩,
  ⟨991, fun S => @Finite.RatioBatch.D991.full_diameter S⟩]
private theorem b929 : Slice 929 993 :=
  checkedSlice entries929 0x8009708308508008308b08008308708008308008508309f08708308508008308d080083097080083080085083087080 (by decide)

private def entries993 : List Entry := [
  ⟨997, fun S => @Finite.RatioBatch.D997.full_diameter S⟩,
  ⟨1009, fun S => @Finite.RatioBatch.D1009.full_diameter S⟩,
  ⟨1013, fun S => @Finite.RatioBatch.D1013.full_diameter S⟩,
  ⟨1019, fun S => @Finite.RatioBatch.D1019.full_diameter S⟩,
  ⟨1021, fun S => @Finite.RatioBatch.D1021.full_diameter S⟩,
  ⟨1031, fun S => @Finite.RatioBatch.D1031.full_diameter S⟩,
  ⟨1033, fun S => @Finite.RatioBatch.D1033.full_diameter S⟩,
  ⟨1039, fun S => @Finite.RatioBatch.D1039.full_diameter S⟩,
  ⟨1049, fun S => @Finite.RatioBatch.D1049.full_diameter S⟩,
  ⟨1051, fun S => @Finite.RatioBatch.D1051.full_diameter S⟩]
private theorem b993 : Slice 993 1057 :=
  checkedSlice entries993 0x8508308008008308508708308009108308008008308d085083080080083085080083080093083091087083080085083 (by decide)

private def entries1057 : List Entry := [
  ⟨1061, fun S => @Finite.RatioBatch.D1061.full_diameter S⟩,
  ⟨1063, fun S => @Finite.RatioBatch.D1063.full_diameter S⟩,
  ⟨1069, fun S => @Finite.RatioBatch.D1069.full_diameter S⟩,
  ⟨1087, fun S => @Finite.RatioBatch.D1087.full_diameter S⟩,
  ⟨1091, fun S => @Finite.RatioBatch.D1091.full_diameter S⟩,
  ⟨1093, fun S => @Finite.RatioBatch.D1093.full_diameter S⟩,
  ⟨1097, fun S => @Finite.RatioBatch.D1097.full_diameter S⟩,
  ⟨1103, fun S => @Finite.RatioBatch.D1103.full_diameter S⟩,
  ⟨1109, fun S => @Finite.RatioBatch.D1109.full_diameter S⟩,
  ⟨1117, fun S => @Finite.RatioBatch.D1117.full_diameter S⟩]
private theorem b1057 : Slice 1057 1121 :=
  checkedSlice entries1057 0x8308008508308b08008308508008308708008308008008308008508309708d08308509d08308008b083080080083087 (by decide)

private def entries1121 : List Entry := [
  ⟨1123, fun S => @Finite.RatioBatch.D1123.full_diameter S⟩,
  ⟨1129, fun S => @Finite.RatioBatch.D1129.full_diameter S⟩,
  ⟨1151, fun S => @Finite.RatioBatch.D1151.full_diameter S⟩,
  ⟨1153, fun S => @Finite.RatioBatch.D1153.full_diameter S⟩,
  ⟨1163, fun S => @Finite.RatioBatch.D1163.full_diameter S⟩,
  ⟨1171, fun S => @Finite.RatioBatch.D1171.full_diameter S⟩,
  ⟨1181, fun S => @Finite.RatioBatch.D1181.full_diameter S⟩]
private theorem b1121 : Slice 1121 1185 :=
  checkedSlice entries1121 0x8708008308b08508308008708308508008309308d08308008008309f08508308709108308508b083080087083080093 (by decide)

private def entries1185 : List Entry := [
  ⟨1187, fun S => @Finite.RatioBatch.D1187.full_diameter S⟩,
  ⟨1193, fun S => @Finite.RatioBatch.D1193.full_diameter S⟩,
  ⟨1201, fun S => @Finite.RatioBatch.D1201.full_diameter S⟩,
  ⟨1213, fun S => @Finite.RatioBatch.D1213.full_diameter S⟩,
  ⟨1217, fun S => @Finite.RatioBatch.D1217.full_diameter S⟩,
  ⟨1223, fun S => @Finite.RatioBatch.D1223.full_diameter S⟩,
  ⟨1229, fun S => @Finite.RatioBatch.D1229.full_diameter S⟩,
  ⟨1231, fun S => @Finite.RatioBatch.D1231.full_diameter S⟩,
  ⟨1237, fun S => @Finite.RatioBatch.D1237.full_diameter S⟩]
private theorem b1185 : Slice 1185 1249 :=
  checkedSlice entries1185 0x9d08308b09108308008508308008008308508008309708008308008708309108508308008b08308508008309d080083 (by decide)

private def entries1249 : List Entry := [
  ⟨1249, fun S => @Finite.RatioBatch.D1249.full_diameter S⟩,
  ⟨1259, fun S => @Finite.RatioBatch.D1259.full_diameter S⟩,
  ⟨1277, fun S => @Finite.RatioBatch.D1277.full_diameter S⟩,
  ⟨1279, fun S => @Finite.RatioBatch.D1279.full_diameter S⟩,
  ⟨1283, fun S => @Finite.RatioBatch.D1283.full_diameter S⟩,
  ⟨1289, fun S => @Finite.RatioBatch.D1289.full_diameter S⟩,
  ⟨1291, fun S => @Finite.RatioBatch.D1291.full_diameter S⟩,
  ⟨1297, fun S => @Finite.RatioBatch.D1297.full_diameter S⟩,
  ⟨1301, fun S => @Finite.RatioBatch.D1301.full_diameter S⟩,
  ⟨1303, fun S => @Finite.RatioBatch.D1303.full_diameter S⟩,
  ⟨1307, fun S => @Finite.RatioBatch.D1307.full_diameter S⟩]
private theorem b1249 : Slice 1249 1313 :=
  checkedSlice entries1249 0x8308708008308008008308008508308008008308508008308008008309309f08308708508308d080083085087083080 (by decide)

private def entries1313 : List Entry := [
  ⟨1319, fun S => @Finite.RatioBatch.D1319.full_diameter S⟩,
  ⟨1321, fun S => @Finite.RatioBatch.D1321.full_diameter S⟩,
  ⟨1327, fun S => @Finite.RatioBatch.D1327.full_diameter S⟩,
  ⟨1361, fun S => @Finite.RatioBatch.D1361.full_diameter S⟩,
  ⟨1367, fun S => @Finite.RatioBatch.D1367.full_diameter S⟩,
  ⟨1373, fun S => @Finite.RatioBatch.D1373.full_diameter S⟩]
private theorem b1313 : Slice 1313 1377 :=
  checkedSlice entries1313 0x850800830a508008309d08008309708508308709308308509108308d08708309f08b08308008508308008008308508d (by decide)

private def entries1377 : List Entry := [
  ⟨1381, fun S => @Finite.RatioBatch.D1381.full_diameter S⟩,
  ⟨1399, fun S => @Finite.RatioBatch.D1399.full_diameter S⟩,
  ⟨1409, fun S => @Finite.RatioBatch.D1409.full_diameter S⟩,
  ⟨1423, fun S => @Finite.RatioBatch.D1423.full_diameter S⟩,
  ⟨1427, fun S => @Finite.RatioBatch.D1427.full_diameter S⟩,
  ⟨1429, fun S => @Finite.RatioBatch.D1429.full_diameter S⟩,
  ⟨1433, fun S => @Finite.RatioBatch.D1433.full_diameter S⟩,
  ⟨1439, fun S => @Finite.RatioBatch.D1439.full_diameter S⟩]
private theorem b1377 : Slice 1377 1441 :=
  checkedSlice entries1377 0x8008308508008308008008308008708308d08508309108008308509708308008b08308708d083093085083080087083 (by decide)

private def entries1441 : List Entry := [
  ⟨1447, fun S => @Finite.RatioBatch.D1447.full_diameter S⟩,
  ⟨1451, fun S => @Finite.RatioBatch.D1451.full_diameter S⟩,
  ⟨1453, fun S => @Finite.RatioBatch.D1453.full_diameter S⟩,
  ⟨1459, fun S => @Finite.RatioBatch.D1459.full_diameter S⟩,
  ⟨1471, fun S => @Finite.RatioBatch.D1471.full_diameter S⟩,
  ⟨1481, fun S => @Finite.RatioBatch.D1481.full_diameter S⟩,
  ⟨1483, fun S => @Finite.RatioBatch.D1483.full_diameter S⟩,
  ⟨1487, fun S => @Finite.RatioBatch.D1487.full_diameter S⟩,
  ⟨1489, fun S => @Finite.RatioBatch.D1489.full_diameter S⟩,
  ⟨1493, fun S => @Finite.RatioBatch.D1493.full_diameter S⟩,
  ⟨1499, fun S => @Finite.RatioBatch.D1499.full_diameter S⟩]
private theorem b1441 : Slice 1441 1505 :=
  checkedSlice entries1441 0x8309308008308508008308008008308008008308708508308008d08308508708308009f08308008008308008508308b (by decide)

private def entries1505 : List Entry := [
  ⟨1511, fun S => @Finite.RatioBatch.D1511.full_diameter S⟩,
  ⟨1523, fun S => @Finite.RatioBatch.D1523.full_diameter S⟩,
  ⟨1531, fun S => @Finite.RatioBatch.D1531.full_diameter S⟩,
  ⟨1543, fun S => @Finite.RatioBatch.D1543.full_diameter S⟩,
  ⟨1549, fun S => @Finite.RatioBatch.D1549.full_diameter S⟩,
  ⟨1553, fun S => @Finite.RatioBatch.D1553.full_diameter S⟩,
  ⟨1559, fun S => @Finite.RatioBatch.D1559.full_diameter S⟩,
  ⟨1567, fun S => @Finite.RatioBatch.D1567.full_diameter S⟩]
private theorem b1505 : Slice 1505 1569 :=
  checkedSlice entries1505 0x8008508308708008308508008308008708308009708309d08508308008b0830850800830870a508309108008308b085 (by decide)

private def entries1569 : List Entry := [
  ⟨1571, fun S => @Finite.RatioBatch.D1571.full_diameter S⟩,
  ⟨1579, fun S => @Finite.RatioBatch.D1579.full_diameter S⟩,
  ⟨1583, fun S => @Finite.RatioBatch.D1583.full_diameter S⟩,
  ⟨1597, fun S => @Finite.RatioBatch.D1597.full_diameter S⟩,
  ⟨1601, fun S => @Finite.RatioBatch.D1601.full_diameter S⟩,
  ⟨1607, fun S => @Finite.RatioBatch.D1607.full_diameter S⟩,
  ⟨1609, fun S => @Finite.RatioBatch.D1609.full_diameter S⟩,
  ⟨1613, fun S => @Finite.RatioBatch.D1613.full_diameter S⟩,
  ⟨1619, fun S => @Finite.RatioBatch.D1619.full_diameter S⟩,
  ⟨1621, fun S => @Finite.RatioBatch.D1621.full_diameter S⟩,
  ⟨1627, fun S => @Finite.RatioBatch.D1627.full_diameter S⟩]
private theorem b1569 : Slice 1569 1633 :=
  checkedSlice entries1569 0x870830800850830800800830850800830800800830870800830800850830a508708308508008308009308308b080083 (by decide)

private def entries1633 : List Entry := [
  ⟨1637, fun S => @Finite.RatioBatch.D1637.full_diameter S⟩,
  ⟨1657, fun S => @Finite.RatioBatch.D1657.full_diameter S⟩,
  ⟨1663, fun S => @Finite.RatioBatch.D1663.full_diameter S⟩,
  ⟨1667, fun S => @Finite.RatioBatch.D1667.full_diameter S⟩,
  ⟨1669, fun S => @Finite.RatioBatch.D1669.full_diameter S⟩,
  ⟨1693, fun S => @Finite.RatioBatch.D1693.full_diameter S⟩]
private theorem b1633 : Slice 1633 1697 :=
  checkedSlice entries1633 0x830800930830870850830a909708308508708308008008308008b08308008508308d09108308509f08308b080083097 (by decide)

private def entries1697 : List Entry := [
  ⟨1697, fun S => @Finite.RatioBatch.D1697.full_diameter S⟩,
  ⟨1699, fun S => @Finite.RatioBatch.D1699.full_diameter S⟩,
  ⟨1709, fun S => @Finite.RatioBatch.D1709.full_diameter S⟩,
  ⟨1721, fun S => @Finite.RatioBatch.D1721.full_diameter S⟩,
  ⟨1723, fun S => @Finite.RatioBatch.D1723.full_diameter S⟩,
  ⟨1733, fun S => @Finite.RatioBatch.D1733.full_diameter S⟩,
  ⟨1741, fun S => @Finite.RatioBatch.D1741.full_diameter S⟩,
  ⟨1747, fun S => @Finite.RatioBatch.D1747.full_diameter S⟩,
  ⟨1753, fun S => @Finite.RatioBatch.D1753.full_diameter S⟩,
  ⟨1759, fun S => @Finite.RatioBatch.D1759.full_diameter S⟩]
private theorem b1697 : Slice 1697 1761 :=
  checkedSlice entries1697 0x800870830800910830800850830800a508308508008308708b08308008008309108508309d08008308508d083080080 (by decide)

private def entries1761 : List Entry := [
  ⟨1777, fun S => @Finite.RatioBatch.D1777.full_diameter S⟩,
  ⟨1783, fun S => @Finite.RatioBatch.D1783.full_diameter S⟩,
  ⟨1787, fun S => @Finite.RatioBatch.D1787.full_diameter S⟩,
  ⟨1789, fun S => @Finite.RatioBatch.D1789.full_diameter S⟩,
  ⟨1801, fun S => @Finite.RatioBatch.D1801.full_diameter S⟩,
  ⟨1811, fun S => @Finite.RatioBatch.D1811.full_diameter S⟩,
  ⟨1823, fun S => @Finite.RatioBatch.D1823.full_diameter S⟩]
private theorem b1761 : Slice 1761 1825 :=
  checkedSlice entries1761 0x8008309109708308708008308d08508308008708308508b08308008008308008d08308008508308709d0830850a9083 (by decide)

private def entries1825 : List Entry := [
  ⟨1831, fun S => @Finite.RatioBatch.D1831.full_diameter S⟩,
  ⟨1847, fun S => @Finite.RatioBatch.D1847.full_diameter S⟩,
  ⟨1861, fun S => @Finite.RatioBatch.D1861.full_diameter S⟩,
  ⟨1867, fun S => @Finite.RatioBatch.D1867.full_diameter S⟩,
  ⟨1871, fun S => @Finite.RatioBatch.D1871.full_diameter S⟩,
  ⟨1873, fun S => @Finite.RatioBatch.D1873.full_diameter S⟩,
  ⟨1877, fun S => @Finite.RatioBatch.D1877.full_diameter S⟩,
  ⟨1879, fun S => @Finite.RatioBatch.D1879.full_diameter S⟩]
private theorem b1825 : Slice 1825 1889 :=
  checkedSlice entries1825 0x8308508708308008008308008008308008508308008b0830850910830ab08008309308708308b08508308009f083085 (by decide)

private def entries1889 : List Entry := [
  ⟨1889, fun S => @Finite.RatioBatch.D1889.full_diameter S⟩,
  ⟨1901, fun S => @Finite.RatioBatch.D1901.full_diameter S⟩,
  ⟨1907, fun S => @Finite.RatioBatch.D1907.full_diameter S⟩,
  ⟨1913, fun S => @Finite.RatioBatch.D1913.full_diameter S⟩,
  ⟨1931, fun S => @Finite.RatioBatch.D1931.full_diameter S⟩,
  ⟨1933, fun S => @Finite.RatioBatch.D1933.full_diameter S⟩,
  ⟨1949, fun S => @Finite.RatioBatch.D1949.full_diameter S⟩,
  ⟨1951, fun S => @Finite.RatioBatch.D1951.full_diameter S⟩]
private theorem b1889 : Slice 1889 1953 :=
  checkedSlice entries1889 0x8008008308509d08308708d0830800800830a908508309109308308508008309708008308b08008308708508309f080 (by decide)

private def entries1953 : List Entry := [
  ⟨1973, fun S => @Finite.RatioBatch.D1973.full_diameter S⟩,
  ⟨1979, fun S => @Finite.RatioBatch.D1979.full_diameter S⟩,
  ⟨1987, fun S => @Finite.RatioBatch.D1987.full_diameter S⟩,
  ⟨1993, fun S => @Finite.RatioBatch.D1993.full_diameter S⟩,
  ⟨1997, fun S => @Finite.RatioBatch.D1997.full_diameter S⟩,
  ⟨1999, fun S => @Finite.RatioBatch.D1999.full_diameter S⟩,
  ⟨2003, fun S => @Finite.RatioBatch.D2003.full_diameter S⟩,
  ⟨2011, fun S => @Finite.RatioBatch.D2011.full_diameter S⟩]
private theorem b1953 : Slice 1953 2017 :=
  checkedSlice entries1953 0x8508308008708308508008308008008308008b08308008508308708008308508008308b08708308d0a5083093085083 (by decide)

private def entries2017 : List Entry := [
  ⟨2017, fun S => @Finite.RatioBatch.D2017.full_diameter S⟩,
  ⟨2027, fun S => @Finite.RatioBatch.D2027.full_diameter S⟩,
  ⟨2029, fun S => @Finite.RatioBatch.D2029.full_diameter S⟩,
  ⟨2039, fun S => @Finite.RatioBatch.D2039.full_diameter S⟩,
  ⟨2053, fun S => @Finite.RatioBatch.D2053.full_diameter S⟩,
  ⟨2063, fun S => @Finite.RatioBatch.D2063.full_diameter S⟩,
  ⟨2069, fun S => @Finite.RatioBatch.D2069.full_diameter S⟩]
private theorem b2017 : Slice 2017 2081 :=
  checkedSlice entries2017 0x8309f08508309308008308508008309d08b08308008708309708508308d0800830850930830800800830870ab083080 (by decide)

private def entries2081 : List Entry := [
  ⟨2081, fun S => @Finite.RatioBatch.D2081.full_diameter S⟩,
  ⟨2083, fun S => @Finite.RatioBatch.D2083.full_diameter S⟩,
  ⟨2087, fun S => @Finite.RatioBatch.D2087.full_diameter S⟩,
  ⟨2089, fun S => @Finite.RatioBatch.D2089.full_diameter S⟩,
  ⟨2099, fun S => @Finite.RatioBatch.D2099.full_diameter S⟩,
  ⟨2111, fun S => @Finite.RatioBatch.D2111.full_diameter S⟩,
  ⟨2113, fun S => @Finite.RatioBatch.D2113.full_diameter S⟩,
  ⟨2129, fun S => @Finite.RatioBatch.D2129.full_diameter S⟩,
  ⟨2131, fun S => @Finite.RatioBatch.D2131.full_diameter S⟩,
  ⟨2137, fun S => @Finite.RatioBatch.D2137.full_diameter S⟩,
  ⟨2141, fun S => @Finite.RatioBatch.D2141.full_diameter S⟩,
  ⟨2143, fun S => @Finite.RatioBatch.D2143.full_diameter S⟩]
private theorem b2081 : Slice 2081 2145 :=
  checkedSlice entries2081 0x8008008308008508308008008308508b08308d09d08308008008308708508308b080083085087083080080083080080 (by decide)

private def entries2145 : List Entry := [
  ⟨2153, fun S => @Finite.RatioBatch.D2153.full_diameter S⟩,
  ⟨2161, fun S => @Finite.RatioBatch.D2161.full_diameter S⟩,
  ⟨2179, fun S => @Finite.RatioBatch.D2179.full_diameter S⟩,
  ⟨2203, fun S => @Finite.RatioBatch.D2203.full_diameter S⟩,
  ⟨2207, fun S => @Finite.RatioBatch.D2207.full_diameter S⟩]
private theorem b2145 : Slice 2145 2209 :=
  checkedSlice entries2145 0x8008308009f08308d08508308708b0830850a50830800870830a908d08308b085083080091083085080083087093083 (by decide)

private def entries2209 : List Entry := [
  ⟨2213, fun S => @Finite.RatioBatch.D2213.full_diameter S⟩,
  ⟨2221, fun S => @Finite.RatioBatch.D2221.full_diameter S⟩,
  ⟨2237, fun S => @Finite.RatioBatch.D2237.full_diameter S⟩,
  ⟨2239, fun S => @Finite.RatioBatch.D2239.full_diameter S⟩,
  ⟨2243, fun S => @Finite.RatioBatch.D2243.full_diameter S⟩,
  ⟨2251, fun S => @Finite.RatioBatch.D2251.full_diameter S⟩,
  ⟨2267, fun S => @Finite.RatioBatch.D2267.full_diameter S⟩,
  ⟨2269, fun S => @Finite.RatioBatch.D2269.full_diameter S⟩]
private theorem b2209 : Slice 2209 2273 :=
  checkedSlice entries2209 0x8308008008309f0870830a508508308008d0830850800830800800830870970830910850830800870830850800830af (by decide)

private def entries2273 : List Entry := [
  ⟨2273, fun S => @Finite.RatioBatch.D2273.full_diameter S⟩,
  ⟨2281, fun S => @Finite.RatioBatch.D2281.full_diameter S⟩,
  ⟨2287, fun S => @Finite.RatioBatch.D2287.full_diameter S⟩,
  ⟨2293, fun S => @Finite.RatioBatch.D2293.full_diameter S⟩,
  ⟨2297, fun S => @Finite.RatioBatch.D2297.full_diameter S⟩,
  ⟨2309, fun S => @Finite.RatioBatch.D2309.full_diameter S⟩,
  ⟨2311, fun S => @Finite.RatioBatch.D2311.full_diameter S⟩,
  ⟨2333, fun S => @Finite.RatioBatch.D2333.full_diameter S⟩]
private theorem b2273 : Slice 2273 2337 :=
  checkedSlice entries2273 0x8508008309108d08309708b08308708508308008008308508708308b08008308009d0830800850830800ab083085080 (by decide)

private def entries2337 : List Entry := [
  ⟨2339, fun S => @Finite.RatioBatch.D2339.full_diameter S⟩,
  ⟨2341, fun S => @Finite.RatioBatch.D2341.full_diameter S⟩,
  ⟨2347, fun S => @Finite.RatioBatch.D2347.full_diameter S⟩,
  ⟨2351, fun S => @Finite.RatioBatch.D2351.full_diameter S⟩,
  ⟨2357, fun S => @Finite.RatioBatch.D2357.full_diameter S⟩,
  ⟨2371, fun S => @Finite.RatioBatch.D2371.full_diameter S⟩,
  ⟨2377, fun S => @Finite.RatioBatch.D2377.full_diameter S⟩,
  ⟨2381, fun S => @Finite.RatioBatch.D2381.full_diameter S⟩,
  ⟨2383, fun S => @Finite.RatioBatch.D2383.full_diameter S⟩,
  ⟨2389, fun S => @Finite.RatioBatch.D2389.full_diameter S⟩,
  ⟨2393, fun S => @Finite.RatioBatch.D2393.full_diameter S⟩,
  ⟨2399, fun S => @Finite.RatioBatch.D2399.full_diameter S⟩]
private theorem b2337 : Slice 2337 2401 :=
  checkedSlice entries2337 0x8008308508008308008708308008008308008508308009708308509108308708008308d080083080085083080080083 (by decide)

private def entries2401 : List Entry := [
  ⟨2411, fun S => @Finite.RatioBatch.D2411.full_diameter S⟩,
  ⟨2417, fun S => @Finite.RatioBatch.D2417.full_diameter S⟩,
  ⟨2423, fun S => @Finite.RatioBatch.D2423.full_diameter S⟩,
  ⟨2437, fun S => @Finite.RatioBatch.D2437.full_diameter S⟩,
  ⟨2441, fun S => @Finite.RatioBatch.D2441.full_diameter S⟩,
  ⟨2447, fun S => @Finite.RatioBatch.D2447.full_diameter S⟩,
  ⟨2459, fun S => @Finite.RatioBatch.D2459.full_diameter S⟩]
private theorem b2401 : Slice 2401 2465 :=
  checkedSlice entries2401 0x8309708008308508b08309f08008308708008308008508308b0870830850800830a908008309308008309d085083087 (by decide)

private def entries2465 : List Entry := [
  ⟨2467, fun S => @Finite.RatioBatch.D2467.full_diameter S⟩,
  ⟨2473, fun S => @Finite.RatioBatch.D2473.full_diameter S⟩,
  ⟨2477, fun S => @Finite.RatioBatch.D2477.full_diameter S⟩,
  ⟨2503, fun S => @Finite.RatioBatch.D2503.full_diameter S⟩,
  ⟨2521, fun S => @Finite.RatioBatch.D2521.full_diameter S⟩]
private theorem b2465 : Slice 2465 2529 :=
  checkedSlice entries2465 0x8708508308008b08308508708308d0970830800a908308b0850830af09308308508d0830a5080083080087083080085 (by decide)

private def entries2529 : List Entry := [
  ⟨2531, fun S => @Finite.RatioBatch.D2531.full_diameter S⟩,
  ⟨2539, fun S => @Finite.RatioBatch.D2539.full_diameter S⟩,
  ⟨2543, fun S => @Finite.RatioBatch.D2543.full_diameter S⟩,
  ⟨2549, fun S => @Finite.RatioBatch.D2549.full_diameter S⟩,
  ⟨2551, fun S => @Finite.RatioBatch.D2551.full_diameter S⟩,
  ⟨2557, fun S => @Finite.RatioBatch.D2557.full_diameter S⟩,
  ⟨2579, fun S => @Finite.RatioBatch.D2579.full_diameter S⟩,
  ⟨2591, fun S => @Finite.RatioBatch.D2591.full_diameter S⟩]
private theorem b2529 : Slice 2529 2593 :=
  checkedSlice entries2529 0x8008308d08508309d08008308509f08308709108308b08d0830800850830800800830850800830800ab083091080083 (by decide)

private def entries2593 : List Entry := [
  ⟨2593, fun S => @Finite.RatioBatch.D2593.full_diameter S⟩,
  ⟨2609, fun S => @Finite.RatioBatch.D2609.full_diameter S⟩,
  ⟨2617, fun S => @Finite.RatioBatch.D2617.full_diameter S⟩,
  ⟨2621, fun S => @Finite.RatioBatch.D2621.full_diameter S⟩,
  ⟨2633, fun S => @Finite.RatioBatch.D2633.full_diameter S⟩,
  ⟨2647, fun S => @Finite.RatioBatch.D2647.full_diameter S⟩]
private theorem b2593 : Slice 2593 2651 :=
  checkedSlice entries2593 0x8308008508309308708308508008308b0a50830ab080083080085083087080083085093083097087083080 (by decide)

private theorem allSlices : Slice 33 2651 :=
  (join (join (join (join (join b33 b97) (join b161 (join b225 b289))) (join (join b353 b417) (join b481 (join b545 b609)))) (join (join (join b673 b737) (join b801 (join b865 b929))) (join (join b993 b1057) (join b1121 (join b1185 b1249))))) (join (join (join (join b1313 b1377) (join b1441 (join b1505 b1569))) (join (join b1633 b1697) (join b1761 (join b1825 b1889)))) (join (join (join b1953 b2017) (join b2081 (join b2145 b2209))) (join (join b2273 (join b2337 b2401)) (join b2465 (join b2529 b2593))))))

theorem prime_periodic {S : Finite.Shape} (lo : 33≤S.d) (hi : S.d≤2650) (hp : S.d.Prime)
    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) :
    PeriodicBound S.points :=
  allSlices S lo (by omega) hp ha hab hbc hcd

#print axioms prime_periodic

end CoverFive.R2Prime
