import CoverFive.R2Primes.Thin0G0
import CoverFive.R2Primes.Thin0G1
import CoverFive.R2Primes.Thin0G2
import CoverFive.R2Primes.Thin0G3
import CoverFive.R2Primes.Thin0G4
import CoverFive.R2Primes.Thin0G5
import CoverFive.R2Primes.Thin0G6
import CoverFive.R2Primes.Thin0G7
import CoverFive.R2Primes.Thin0G8
import CoverFive.R2Primes.Thin0G9
import CoverFive.R2Primes.Thin0G10
import CoverFive.R2Primes.Thin0G11
import CoverFive.R2Primes.Thin1G0
import CoverFive.R2Primes.Thin1G1
import CoverFive.R2Primes.Thin1G2
import CoverFive.R2Primes.Thin1G3
import CoverFive.R2Primes.Thin1G4
import CoverFive.R2Primes.Thin1G5
import CoverFive.R2Primes.Thin1G6
import CoverFive.R2Primes.Thin1G7
import CoverFive.R2Primes.Thin1G8
import CoverFive.R2Primes.Thin1G9
import CoverFive.R2Primes.Thin1G10
import CoverFive.R2Primes.Thin1G11
import CoverFive.R2Primes.Thin2G0
import CoverFive.R2Primes.Thin2G1
import CoverFive.R2Primes.Thin2G2
import CoverFive.R2Primes.Thin2G3
import CoverFive.R2Primes.Thin2G4
import CoverFive.R2Primes.Thin2G5
import CoverFive.R2Primes.Thin2G6
import CoverFive.R2Primes.Thin2G7
import CoverFive.R2Primes.Thin2G8
import CoverFive.R2Primes.Thin2G9
import CoverFive.R2Primes.Thin2G10
import CoverFive.R2Primes.Thin2G11
import CoverFive.R2Primes.Thin3G0
import CoverFive.R2Primes.Thin3G1
import CoverFive.R2Primes.Thin3G2
import CoverFive.R2Primes.Thin3G3
import CoverFive.R2Primes.Thin3G4
import CoverFive.R2Primes.Thin3G5
import CoverFive.R2Primes.Thin3G6
import CoverFive.R2Primes.Thin3G7
import CoverFive.R2Primes.Thin3G8
import CoverFive.R2Primes.Thin3G9
import CoverFive.R2Primes.Thin3G10
import CoverFive.R2Primes.Thin3G11
import CoverFive.R2Primes.Thin4G0
import CoverFive.R2Primes.Thin4G1
import CoverFive.R2Primes.Thin4G2
import CoverFive.R2Primes.Thin4G3
import CoverFive.R2Primes.Thin4G4
import CoverFive.R2Primes.Thin4G5
import CoverFive.R2Primes.Thin4G6
import CoverFive.R2Primes.Thin4G7
import CoverFive.R2Primes.Thin4G8
import CoverFive.R2Primes.Thin4G9
import CoverFive.R2Primes.Thin4G10
import CoverFive.R2Primes.Thin4G11
import CoverFive.R2Primes.Thin5G0
import CoverFive.R2Primes.Thin5G1
import CoverFive.R2Primes.Thin5G2
import CoverFive.R2Primes.Thin5G3
import CoverFive.R2Primes.Thin5G4
import CoverFive.R2Primes.Thin5G5
import CoverFive.R2Primes.Thin5G6
import CoverFive.R2Primes.Thin5G7
import CoverFive.R2Primes.Thin5G8
import CoverFive.R2Primes.Thin5G9
import CoverFive.R2Primes.Thin5G10
import CoverFive.R2Primes.Thin5G11
import CoverFive.R2Primes.Thin6G0
import CoverFive.R2Primes.Thin6G1
import CoverFive.R2Primes.Thin6G2
import CoverFive.R2Primes.Thin6G3
import CoverFive.R2Primes.Thin6G4
import CoverFive.R2Primes.Thin6G5
import CoverFive.R2Primes.Thin6G6
import CoverFive.R2Primes.Thin6G7
import CoverFive.R2Primes.Thin6G8
import CoverFive.R2Primes.Thin6G9
import CoverFive.R2Primes.Thin6G10
import CoverFive.R2Primes.Thin6G11
import CoverFive.R2Primes.Thin7G0
import CoverFive.R2Primes.Thin7G1
import CoverFive.R2Primes.Thin7G2
import CoverFive.R2Primes.Thin7G3
import CoverFive.R2Primes.Thin7G4
import CoverFive.R2Primes.Thin7G5
import CoverFive.R2Primes.Thin7G6
import CoverFive.R2Primes.Thin7G7
import CoverFive.R2Primes.Thin7G8
import CoverFive.R2Primes.Thin7G9
import CoverFive.R2Primes.Thin7G10
import CoverFive.R2Primes.Thin7G11
import CoverFive.R2PrimeCore

namespace CoverFive.R2Prime

private def thinEntries : List Entry := [
  ⟨311, fun S => @Finite.RatioBatch.D311.full_diameter S⟩,
  ⟨397, fun S => @Finite.RatioBatch.D397.full_diameter S⟩,
  ⟨431, fun S => @Finite.RatioBatch.D431.full_diameter S⟩,
  ⟨439, fun S => @Finite.RatioBatch.D439.full_diameter S⟩,
  ⟨461, fun S => @Finite.RatioBatch.D461.full_diameter S⟩,
  ⟨463, fun S => @Finite.RatioBatch.D463.full_diameter S⟩,
  ⟨467, fun S => @Finite.RatioBatch.D467.full_diameter S⟩,
  ⟨479, fun S => @Finite.RatioBatch.D479.full_diameter S⟩,
  ⟨509, fun S => @Finite.RatioBatch.D509.full_diameter S⟩,
  ⟨523, fun S => @Finite.RatioBatch.D523.full_diameter S⟩,
  ⟨547, fun S => @Finite.RatioBatch.D547.full_diameter S⟩,
  ⟨557, fun S => @Finite.RatioBatch.D557.full_diameter S⟩,
  ⟨587, fun S => @Finite.RatioBatch.D587.full_diameter S⟩,
  ⟨593, fun S => @Finite.RatioBatch.D593.full_diameter S⟩,
  ⟨599, fun S => @Finite.RatioBatch.D599.full_diameter S⟩,
  ⟨607, fun S => @Finite.RatioBatch.D607.full_diameter S⟩,
  ⟨613, fun S => @Finite.RatioBatch.D613.full_diameter S⟩,
  ⟨617, fun S => @Finite.RatioBatch.D617.full_diameter S⟩,
  ⟨619, fun S => @Finite.RatioBatch.D619.full_diameter S⟩,
  ⟨647, fun S => @Finite.RatioBatch.D647.full_diameter S⟩,
  ⟨653, fun S => @Finite.RatioBatch.D653.full_diameter S⟩,
  ⟨659, fun S => @Finite.RatioBatch.D659.full_diameter S⟩,
  ⟨661, fun S => @Finite.RatioBatch.D661.full_diameter S⟩,
  ⟨673, fun S => @Finite.RatioBatch.D673.full_diameter S⟩,
  ⟨677, fun S => @Finite.RatioBatch.D677.full_diameter S⟩,
  ⟨683, fun S => @Finite.RatioBatch.D683.full_diameter S⟩,
  ⟨691, fun S => @Finite.RatioBatch.D691.full_diameter S⟩,
  ⟨709, fun S => @Finite.RatioBatch.D709.full_diameter S⟩,
  ⟨719, fun S => @Finite.RatioBatch.D719.full_diameter S⟩,
  ⟨727, fun S => @Finite.RatioBatch.D727.full_diameter S⟩,
  ⟨739, fun S => @Finite.RatioBatch.D739.full_diameter S⟩,
  ⟨743, fun S => @Finite.RatioBatch.D743.full_diameter S⟩,
  ⟨751, fun S => @Finite.RatioBatch.D751.full_diameter S⟩,
  ⟨757, fun S => @Finite.RatioBatch.D757.full_diameter S⟩,
  ⟨761, fun S => @Finite.RatioBatch.D761.full_diameter S⟩,
  ⟨769, fun S => @Finite.RatioBatch.D769.full_diameter S⟩,
  ⟨773, fun S => @Finite.RatioBatch.D773.full_diameter S⟩,
  ⟨787, fun S => @Finite.RatioBatch.D787.full_diameter S⟩,
  ⟨797, fun S => @Finite.RatioBatch.D797.full_diameter S⟩,
  ⟨809, fun S => @Finite.RatioBatch.D809.full_diameter S⟩,
  ⟨821, fun S => @Finite.RatioBatch.D821.full_diameter S⟩,
  ⟨823, fun S => @Finite.RatioBatch.D823.full_diameter S⟩,
  ⟨827, fun S => @Finite.RatioBatch.D827.full_diameter S⟩,
  ⟨829, fun S => @Finite.RatioBatch.D829.full_diameter S⟩,
  ⟨839, fun S => @Finite.RatioBatch.D839.full_diameter S⟩,
  ⟨853, fun S => @Finite.RatioBatch.D853.full_diameter S⟩,
  ⟨857, fun S => @Finite.RatioBatch.D857.full_diameter S⟩,
  ⟨859, fun S => @Finite.RatioBatch.D859.full_diameter S⟩,
  ⟨863, fun S => @Finite.RatioBatch.D863.full_diameter S⟩,
  ⟨877, fun S => @Finite.RatioBatch.D877.full_diameter S⟩,
  ⟨881, fun S => @Finite.RatioBatch.D881.full_diameter S⟩,
  ⟨883, fun S => @Finite.RatioBatch.D883.full_diameter S⟩,
  ⟨887, fun S => @Finite.RatioBatch.D887.full_diameter S⟩,
  ⟨907, fun S => @Finite.RatioBatch.D907.full_diameter S⟩,
  ⟨911, fun S => @Finite.RatioBatch.D911.full_diameter S⟩,
  ⟨919, fun S => @Finite.RatioBatch.D919.full_diameter S⟩,
  ⟨929, fun S => @Finite.RatioBatch.D929.full_diameter S⟩,
  ⟨937, fun S => @Finite.RatioBatch.D937.full_diameter S⟩,
  ⟨941, fun S => @Finite.RatioBatch.D941.full_diameter S⟩,
  ⟨947, fun S => @Finite.RatioBatch.D947.full_diameter S⟩,
  ⟨953, fun S => @Finite.RatioBatch.D953.full_diameter S⟩,
  ⟨967, fun S => @Finite.RatioBatch.D967.full_diameter S⟩,
  ⟨971, fun S => @Finite.RatioBatch.D971.full_diameter S⟩,
  ⟨977, fun S => @Finite.RatioBatch.D977.full_diameter S⟩,
  ⟨983, fun S => @Finite.RatioBatch.D983.full_diameter S⟩,
  ⟨991, fun S => @Finite.RatioBatch.D991.full_diameter S⟩,
  ⟨997, fun S => @Finite.RatioBatch.D997.full_diameter S⟩,
  ⟨1009, fun S => @Finite.RatioBatch.D1009.full_diameter S⟩,
  ⟨1013, fun S => @Finite.RatioBatch.D1013.full_diameter S⟩,
  ⟨1019, fun S => @Finite.RatioBatch.D1019.full_diameter S⟩,
  ⟨1021, fun S => @Finite.RatioBatch.D1021.full_diameter S⟩,
  ⟨1031, fun S => @Finite.RatioBatch.D1031.full_diameter S⟩,
  ⟨1033, fun S => @Finite.RatioBatch.D1033.full_diameter S⟩,
  ⟨1039, fun S => @Finite.RatioBatch.D1039.full_diameter S⟩,
  ⟨1049, fun S => @Finite.RatioBatch.D1049.full_diameter S⟩,
  ⟨1051, fun S => @Finite.RatioBatch.D1051.full_diameter S⟩,
  ⟨1061, fun S => @Finite.RatioBatch.D1061.full_diameter S⟩,
  ⟨1063, fun S => @Finite.RatioBatch.D1063.full_diameter S⟩,
  ⟨1069, fun S => @Finite.RatioBatch.D1069.full_diameter S⟩,
  ⟨1087, fun S => @Finite.RatioBatch.D1087.full_diameter S⟩,
  ⟨1091, fun S => @Finite.RatioBatch.D1091.full_diameter S⟩,
  ⟨1093, fun S => @Finite.RatioBatch.D1093.full_diameter S⟩,
  ⟨1097, fun S => @Finite.RatioBatch.D1097.full_diameter S⟩,
  ⟨1103, fun S => @Finite.RatioBatch.D1103.full_diameter S⟩,
  ⟨1109, fun S => @Finite.RatioBatch.D1109.full_diameter S⟩,
  ⟨1117, fun S => @Finite.RatioBatch.D1117.full_diameter S⟩,
  ⟨1123, fun S => @Finite.RatioBatch.D1123.full_diameter S⟩,
  ⟨1129, fun S => @Finite.RatioBatch.D1129.full_diameter S⟩,
  ⟨1151, fun S => @Finite.RatioBatch.D1151.full_diameter S⟩,
  ⟨1153, fun S => @Finite.RatioBatch.D1153.full_diameter S⟩,
  ⟨1163, fun S => @Finite.RatioBatch.D1163.full_diameter S⟩,
  ⟨1171, fun S => @Finite.RatioBatch.D1171.full_diameter S⟩,
  ⟨1181, fun S => @Finite.RatioBatch.D1181.full_diameter S⟩,
  ⟨1187, fun S => @Finite.RatioBatch.D1187.full_diameter S⟩,
  ⟨1193, fun S => @Finite.RatioBatch.D1193.full_diameter S⟩,
  ⟨1201, fun S => @Finite.RatioBatch.D1201.full_diameter S⟩,
  ⟨1213, fun S => @Finite.RatioBatch.D1213.full_diameter S⟩,
  ⟨1217, fun S => @Finite.RatioBatch.D1217.full_diameter S⟩,
  ⟨1223, fun S => @Finite.RatioBatch.D1223.full_diameter S⟩,
  ⟨1229, fun S => @Finite.RatioBatch.D1229.full_diameter S⟩,
  ⟨1231, fun S => @Finite.RatioBatch.D1231.full_diameter S⟩,
  ⟨1237, fun S => @Finite.RatioBatch.D1237.full_diameter S⟩,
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
  ⟨1307, fun S => @Finite.RatioBatch.D1307.full_diameter S⟩,
  ⟨1319, fun S => @Finite.RatioBatch.D1319.full_diameter S⟩,
  ⟨1321, fun S => @Finite.RatioBatch.D1321.full_diameter S⟩,
  ⟨1327, fun S => @Finite.RatioBatch.D1327.full_diameter S⟩,
  ⟨1361, fun S => @Finite.RatioBatch.D1361.full_diameter S⟩,
  ⟨1367, fun S => @Finite.RatioBatch.D1367.full_diameter S⟩,
  ⟨1373, fun S => @Finite.RatioBatch.D1373.full_diameter S⟩,
  ⟨1381, fun S => @Finite.RatioBatch.D1381.full_diameter S⟩,
  ⟨1399, fun S => @Finite.RatioBatch.D1399.full_diameter S⟩,
  ⟨1409, fun S => @Finite.RatioBatch.D1409.full_diameter S⟩,
  ⟨1423, fun S => @Finite.RatioBatch.D1423.full_diameter S⟩,
  ⟨1427, fun S => @Finite.RatioBatch.D1427.full_diameter S⟩,
  ⟨1429, fun S => @Finite.RatioBatch.D1429.full_diameter S⟩,
  ⟨1433, fun S => @Finite.RatioBatch.D1433.full_diameter S⟩,
  ⟨1439, fun S => @Finite.RatioBatch.D1439.full_diameter S⟩,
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
  ⟨1499, fun S => @Finite.RatioBatch.D1499.full_diameter S⟩,
  ⟨1511, fun S => @Finite.RatioBatch.D1511.full_diameter S⟩,
  ⟨1523, fun S => @Finite.RatioBatch.D1523.full_diameter S⟩,
  ⟨1531, fun S => @Finite.RatioBatch.D1531.full_diameter S⟩,
  ⟨1543, fun S => @Finite.RatioBatch.D1543.full_diameter S⟩,
  ⟨1549, fun S => @Finite.RatioBatch.D1549.full_diameter S⟩,
  ⟨1553, fun S => @Finite.RatioBatch.D1553.full_diameter S⟩,
  ⟨1559, fun S => @Finite.RatioBatch.D1559.full_diameter S⟩,
  ⟨1567, fun S => @Finite.RatioBatch.D1567.full_diameter S⟩,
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
  ⟨1627, fun S => @Finite.RatioBatch.D1627.full_diameter S⟩,
  ⟨1637, fun S => @Finite.RatioBatch.D1637.full_diameter S⟩,
  ⟨1657, fun S => @Finite.RatioBatch.D1657.full_diameter S⟩,
  ⟨1663, fun S => @Finite.RatioBatch.D1663.full_diameter S⟩,
  ⟨1667, fun S => @Finite.RatioBatch.D1667.full_diameter S⟩,
  ⟨1669, fun S => @Finite.RatioBatch.D1669.full_diameter S⟩,
  ⟨1693, fun S => @Finite.RatioBatch.D1693.full_diameter S⟩,
  ⟨1697, fun S => @Finite.RatioBatch.D1697.full_diameter S⟩,
  ⟨1699, fun S => @Finite.RatioBatch.D1699.full_diameter S⟩,
  ⟨1709, fun S => @Finite.RatioBatch.D1709.full_diameter S⟩,
  ⟨1721, fun S => @Finite.RatioBatch.D1721.full_diameter S⟩,
  ⟨1723, fun S => @Finite.RatioBatch.D1723.full_diameter S⟩,
  ⟨1733, fun S => @Finite.RatioBatch.D1733.full_diameter S⟩,
  ⟨1741, fun S => @Finite.RatioBatch.D1741.full_diameter S⟩,
  ⟨1747, fun S => @Finite.RatioBatch.D1747.full_diameter S⟩,
  ⟨1753, fun S => @Finite.RatioBatch.D1753.full_diameter S⟩,
  ⟨1759, fun S => @Finite.RatioBatch.D1759.full_diameter S⟩,
  ⟨1777, fun S => @Finite.RatioBatch.D1777.full_diameter S⟩,
  ⟨1783, fun S => @Finite.RatioBatch.D1783.full_diameter S⟩,
  ⟨1787, fun S => @Finite.RatioBatch.D1787.full_diameter S⟩,
  ⟨1789, fun S => @Finite.RatioBatch.D1789.full_diameter S⟩,
  ⟨1801, fun S => @Finite.RatioBatch.D1801.full_diameter S⟩,
  ⟨1811, fun S => @Finite.RatioBatch.D1811.full_diameter S⟩,
  ⟨1823, fun S => @Finite.RatioBatch.D1823.full_diameter S⟩,
  ⟨1831, fun S => @Finite.RatioBatch.D1831.full_diameter S⟩,
  ⟨1847, fun S => @Finite.RatioBatch.D1847.full_diameter S⟩,
  ⟨1861, fun S => @Finite.RatioBatch.D1861.full_diameter S⟩,
  ⟨1867, fun S => @Finite.RatioBatch.D1867.full_diameter S⟩,
  ⟨1871, fun S => @Finite.RatioBatch.D1871.full_diameter S⟩,
  ⟨1873, fun S => @Finite.RatioBatch.D1873.full_diameter S⟩,
  ⟨1877, fun S => @Finite.RatioBatch.D1877.full_diameter S⟩,
  ⟨1879, fun S => @Finite.RatioBatch.D1879.full_diameter S⟩,
  ⟨1889, fun S => @Finite.RatioBatch.D1889.full_diameter S⟩,
  ⟨1901, fun S => @Finite.RatioBatch.D1901.full_diameter S⟩,
  ⟨1907, fun S => @Finite.RatioBatch.D1907.full_diameter S⟩,
  ⟨1913, fun S => @Finite.RatioBatch.D1913.full_diameter S⟩,
  ⟨1931, fun S => @Finite.RatioBatch.D1931.full_diameter S⟩,
  ⟨1933, fun S => @Finite.RatioBatch.D1933.full_diameter S⟩,
  ⟨1949, fun S => @Finite.RatioBatch.D1949.full_diameter S⟩,
  ⟨1951, fun S => @Finite.RatioBatch.D1951.full_diameter S⟩,
  ⟨1973, fun S => @Finite.RatioBatch.D1973.full_diameter S⟩,
  ⟨1979, fun S => @Finite.RatioBatch.D1979.full_diameter S⟩,
  ⟨1987, fun S => @Finite.RatioBatch.D1987.full_diameter S⟩,
  ⟨1993, fun S => @Finite.RatioBatch.D1993.full_diameter S⟩,
  ⟨1997, fun S => @Finite.RatioBatch.D1997.full_diameter S⟩,
  ⟨1999, fun S => @Finite.RatioBatch.D1999.full_diameter S⟩,
  ⟨2003, fun S => @Finite.RatioBatch.D2003.full_diameter S⟩,
  ⟨2011, fun S => @Finite.RatioBatch.D2011.full_diameter S⟩,
  ⟨2017, fun S => @Finite.RatioBatch.D2017.full_diameter S⟩,
  ⟨2027, fun S => @Finite.RatioBatch.D2027.full_diameter S⟩,
  ⟨2029, fun S => @Finite.RatioBatch.D2029.full_diameter S⟩,
  ⟨2039, fun S => @Finite.RatioBatch.D2039.full_diameter S⟩,
  ⟨2053, fun S => @Finite.RatioBatch.D2053.full_diameter S⟩,
  ⟨2063, fun S => @Finite.RatioBatch.D2063.full_diameter S⟩,
  ⟨2069, fun S => @Finite.RatioBatch.D2069.full_diameter S⟩,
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
  ⟨2143, fun S => @Finite.RatioBatch.D2143.full_diameter S⟩,
  ⟨2153, fun S => @Finite.RatioBatch.D2153.full_diameter S⟩,
  ⟨2161, fun S => @Finite.RatioBatch.D2161.full_diameter S⟩,
  ⟨2179, fun S => @Finite.RatioBatch.D2179.full_diameter S⟩,
  ⟨2203, fun S => @Finite.RatioBatch.D2203.full_diameter S⟩,
  ⟨2207, fun S => @Finite.RatioBatch.D2207.full_diameter S⟩,
  ⟨2213, fun S => @Finite.RatioBatch.D2213.full_diameter S⟩,
  ⟨2221, fun S => @Finite.RatioBatch.D2221.full_diameter S⟩,
  ⟨2237, fun S => @Finite.RatioBatch.D2237.full_diameter S⟩,
  ⟨2239, fun S => @Finite.RatioBatch.D2239.full_diameter S⟩,
  ⟨2243, fun S => @Finite.RatioBatch.D2243.full_diameter S⟩,
  ⟨2251, fun S => @Finite.RatioBatch.D2251.full_diameter S⟩,
  ⟨2267, fun S => @Finite.RatioBatch.D2267.full_diameter S⟩,
  ⟨2269, fun S => @Finite.RatioBatch.D2269.full_diameter S⟩,
  ⟨2273, fun S => @Finite.RatioBatch.D2273.full_diameter S⟩,
  ⟨2281, fun S => @Finite.RatioBatch.D2281.full_diameter S⟩,
  ⟨2287, fun S => @Finite.RatioBatch.D2287.full_diameter S⟩,
  ⟨2293, fun S => @Finite.RatioBatch.D2293.full_diameter S⟩,
  ⟨2297, fun S => @Finite.RatioBatch.D2297.full_diameter S⟩,
  ⟨2309, fun S => @Finite.RatioBatch.D2309.full_diameter S⟩,
  ⟨2311, fun S => @Finite.RatioBatch.D2311.full_diameter S⟩,
  ⟨2333, fun S => @Finite.RatioBatch.D2333.full_diameter S⟩,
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
  ⟨2399, fun S => @Finite.RatioBatch.D2399.full_diameter S⟩,
  ⟨2411, fun S => @Finite.RatioBatch.D2411.full_diameter S⟩,
  ⟨2417, fun S => @Finite.RatioBatch.D2417.full_diameter S⟩,
  ⟨2423, fun S => @Finite.RatioBatch.D2423.full_diameter S⟩,
  ⟨2437, fun S => @Finite.RatioBatch.D2437.full_diameter S⟩,
  ⟨2441, fun S => @Finite.RatioBatch.D2441.full_diameter S⟩,
  ⟨2447, fun S => @Finite.RatioBatch.D2447.full_diameter S⟩,
  ⟨2459, fun S => @Finite.RatioBatch.D2459.full_diameter S⟩,
  ⟨2467, fun S => @Finite.RatioBatch.D2467.full_diameter S⟩,
  ⟨2473, fun S => @Finite.RatioBatch.D2473.full_diameter S⟩,
  ⟨2477, fun S => @Finite.RatioBatch.D2477.full_diameter S⟩,
  ⟨2503, fun S => @Finite.RatioBatch.D2503.full_diameter S⟩,
  ⟨2521, fun S => @Finite.RatioBatch.D2521.full_diameter S⟩,
  ⟨2531, fun S => @Finite.RatioBatch.D2531.full_diameter S⟩,
  ⟨2539, fun S => @Finite.RatioBatch.D2539.full_diameter S⟩,
  ⟨2543, fun S => @Finite.RatioBatch.D2543.full_diameter S⟩,
  ⟨2549, fun S => @Finite.RatioBatch.D2549.full_diameter S⟩,
  ⟨2551, fun S => @Finite.RatioBatch.D2551.full_diameter S⟩,
  ⟨2557, fun S => @Finite.RatioBatch.D2557.full_diameter S⟩,
  ⟨2579, fun S => @Finite.RatioBatch.D2579.full_diameter S⟩,
  ⟨2591, fun S => @Finite.RatioBatch.D2591.full_diameter S⟩,
  ⟨2593, fun S => @Finite.RatioBatch.D2593.full_diameter S⟩,
  ⟨2609, fun S => @Finite.RatioBatch.D2609.full_diameter S⟩,
  ⟨2617, fun S => @Finite.RatioBatch.D2617.full_diameter S⟩,
  ⟨2621, fun S => @Finite.RatioBatch.D2621.full_diameter S⟩,
  ⟨2633, fun S => @Finite.RatioBatch.D2633.full_diameter S⟩,
  ⟨2647, fun S => @Finite.RatioBatch.D2647.full_diameter S⟩]

def thinDiameters : List ℕ := thinEntries.map Entry.diameter

theorem thin_periodic {S : Finite.Shape} (h : S.d ∈ thinDiameters)
    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) :
    PeriodicBound S.points := fromEntries thinEntries h ha hab hbc hcd

end CoverFive.R2Prime
