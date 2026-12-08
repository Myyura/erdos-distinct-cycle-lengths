module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1138
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 267), (270, 264), (294, 290), (282, 302), (269, 265), (336, 342), (314, 286), (270, 264), (269, 265), (294, 314), (268, 266), (300, 295), (304, 301), (269, 265), (302, 298)]
def word : Nat → Nat := fun i => (masks0_126[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1105,1147),[1]⟩,
  ⟨(1123,1129),[0]⟩,
  ⟨(1153,1160),[2]⟩,
  ⟨(1159,1187),[14]⟩,
  ⟨(1165,1172),[35]⟩,
  ⟨(1405,1410),[44]⟩,
  ⟨(1433,1448),[6]⟩,
  ⟨(1684,1705),[34]⟩,
  ⟨(1685,1712),[3, 4]⟩,
  ⟨(1692,1706),[15]⟩,
  ⟨(1801,1814),[47]⟩,
  ⟨(1908,1963),[18]⟩,
  ⟨(1913,1942),[20]⟩,
  ⟨(1950,1968),[40]⟩,
  ⟨(1954,1982),[25]⟩,
  ⟨(1959,1961),[24]⟩,
  ⟨(1960,1990),[39]⟩,
  ⟨(1963,1971),[38]⟩,
  ⟨(1965,1969),[41]⟩,
  ⟨(1985,2014),[42]⟩,
  ⟨(1988,2011),[45]⟩,
  ⟨(1994,2018),[26]⟩,
  ⟨(2010,2055),[8]⟩,
  ⟨(2013,2015),[27]⟩,
  ⟨(2032,2033),[7]⟩,
  ⟨(2037,2040),[30]⟩,
  ⟨(2037,2056),[32]⟩,
  ⟨(2051,2095),[13]⟩,
  ⟨(2054,2076),[11]⟩,
  ⟨(2055,2059),[10]⟩,
  ⟨(2056,2074),[12]⟩,
  ⟨(2210,2271),[5]⟩,
  ⟨(2261,2273),[36]⟩,
  ⟨(2271,2272),[16]⟩,
  ⟨(2333,2334),[46, 49]⟩,
  ⟨(2507,2548),[19]⟩,
  ⟨(2512,2527),[21]⟩,
  ⟨(2529,2591),[23]⟩,
  ⟨(2534,2570),[22]⟩,
  ⟨(2586,2597),[43]⟩,
  ⟨(2592,2620),[29]⟩,
  ⟨(2595,2601),[28]⟩,
  ⟨(2609,2640),[9]⟩,
  ⟨(2620,2641),[31]⟩,
  ⟨(2638,2639),[33]⟩,
  ⟨(2786,2832),[37]⟩,
  ⟨(2797,2830),[17]⟩,
  ⟨(2852,2867),[48]⟩,
  ⟨(2890,2922),[50]⟩,
  ⟨(2898,2914),[51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1138
