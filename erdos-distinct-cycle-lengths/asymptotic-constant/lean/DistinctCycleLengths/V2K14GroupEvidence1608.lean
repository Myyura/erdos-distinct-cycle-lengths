module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1608
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 289), (270, 266), (272, 270), (273, 266), (274, 271), (271, 271), (272, 273), (271, 271), (270, 272), (291, 290), (292, 287), (270, 272), (274, 266), (294, 290), (294, 293)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1111,1127),[29]⟩,
  ⟨(1115,1130),[28]⟩,
  ⟨(1119,1125),[43]⟩,
  ⟨(1123,1133),[0]⟩,
  ⟨(1128,1130),[2]⟩,
  ⟨(1633,1651),[18]⟩,
  ⟨(1635,1655),[3]⟩,
  ⟨(1636,1650),[32]⟩,
  ⟨(1636,1656),[5]⟩,
  ⟨(1639,1650),[22]⟩,
  ⟨(1640,1658),[4]⟩,
  ⟨(1641,1648),[7]⟩,
  ⟨(1642,1649),[9, 36]⟩,
  ⟨(1644,1647),[8]⟩,
  ⟨(1650,1670),[15]⟩,
  ⟨(1656,1674),[30]⟩,
  ⟨(1660,1671),[42]⟩,
  ⟨(1663,1672),[27]⟩,
  ⟨(1665,1675),[1]⟩,
  ⟨(2191,2216),[13]⟩,
  ⟨(2195,2217),[16]⟩,
  ⟨(2198,2216),[31]⟩,
  ⟨(2200,2217),[26]⟩,
  ⟨(2208,2213),[41]⟩,
  ⟨(2212,2238),[20, 44]⟩,
  ⟨(2213,2239),[46]⟩,
  ⟨(2215,2237),[21, 34]⟩,
  ⟨(2216,2240),[19]⟩,
  ⟨(2217,2241),[6, 45]⟩,
  ⟨(2218,2231),[48]⟩,
  ⟨(2218,2236),[35]⟩,
  ⟨(2218,2237),[24]⟩,
  ⟨(2219,2232),[50]⟩,
  ⟨(2219,2239),[33]⟩,
  ⟨(2220,2235),[23]⟩,
  ⟨(2221,2230),[49]⟩,
  ⟨(2221,2236),[38]⟩,
  ⟨(2223,2234),[37]⟩,
  ⟨(2223,2240),[25]⟩,
  ⟨(2225,2238),[10]⟩,
  ⟨(2226,2239),[39]⟩,
  ⟨(2698,2717),[11]⟩,
  ⟨(2733,2758),[52]⟩,
  ⟨(2736,2763),[14]⟩,
  ⟨(2737,2759),[17]⟩,
  ⟨(2739,2758),[12]⟩,
  ⟨(2745,2758),[40]⟩,
  ⟨(2794,2824),[47]⟩,
  ⟨(2802,2821),[51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1608
