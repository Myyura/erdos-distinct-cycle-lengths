module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1146
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(255, 299), (307, 279), (367, 315), (283, 279), (283, 279), (231, 275), (283, 279), (303, 299), (307, 279), (283, 255), (303, 275), (259, 327), (283, 279), (283, 279), (279, 275)]
def word : Nat → Nat := fun i => (masks0_124[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1124),[14]⟩,
  ⟨(1124,1188),[26]⟩,
  ⟨(1136,1152),[1]⟩,
  ⟨(1148,1180),[23]⟩,
  ⟨(1168,1184),[0]⟩,
  ⟨(1411,1415),[3, 36]⟩,
  ⟨(1638,1662),[27]⟩,
  ⟨(1666,1738),[11]⟩,
  ⟨(1682,1850),[40]⟩,
  ⟨(1694,1718),[24]⟩,
  ⟨(1746,1770),[2]⟩,
  ⟨(1921,1925),[30]⟩,
  ⟨(1921,1965),[50]⟩,
  ⟨(1921,2021),[44]⟩,
  ⟨(1925,2017),[9]⟩,
  ⟨(1941,1945),[32]⟩,
  ⟨(1941,2041),[46]⟩,
  ⟨(1945,2037),[7]⟩,
  ⟨(1965,1969),[15]⟩,
  ⟨(1973,2017),[21]⟩,
  ⟨(1981,1985),[29]⟩,
  ⟨(1981,2081),[43]⟩,
  ⟨(1985,2085),[4]⟩,
  ⟨(1993,1997),[5, 34]⟩,
  ⟨(1993,2037),[19]⟩,
  ⟨(2005,2105),[6]⟩,
  ⟨(2029,2033),[10]⟩,
  ⟨(2029,2081),[22]⟩,
  ⟨(2033,2037),[35]⟩,
  ⟨(2053,2057),[33]⟩,
  ⟨(2212,2276),[12]⟩,
  ⟨(2220,2300),[41]⟩,
  ⟨(2224,2240),[28]⟩,
  ⟨(2312,2328),[25]⟩,
  ⟨(2312,2392),[37]⟩,
  ⟨(2507,2543),[48]⟩,
  ⟨(2535,2643),[16]⟩,
  ⟨(2543,2555),[17]⟩,
  ⟨(2547,2583),[49]⟩,
  ⟨(2555,2663),[18]⟩,
  ⟨(2559,2571),[31]⟩,
  ⟨(2559,2667),[45]⟩,
  ⟨(2567,2603),[47]⟩,
  ⟨(2607,2619),[8]⟩,
  ⟨(2607,2667),[20]⟩,
  ⟨(2766,2822),[51]⟩,
  ⟨(2798,2886),[42]⟩,
  ⟨(2830,2886),[13]⟩,
  ⟨(2842,2850),[38]⟩,
  ⟨(2850,2938),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1146
