module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1127
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(322, 302), (358, 340), (284, 286), (268, 270), (270, 286), (262, 242), (324, 326), (324, 326), (284, 281), (336, 354), (324, 326), (324, 338)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1220),[2]⟩,
  ⟨(1187,1194),[8]⟩,
  ⟨(1194,1228),[14]⟩,
  ⟨(1210,1212),[3]⟩,
  ⟨(1451,1496),[7]⟩,
  ⟨(1481,1484),[21]⟩,
  ⟨(1482,1517),[25]⟩,
  ⟨(1564,1596),[1]⟩,
  ⟨(1570,1574),[19]⟩,
  ⟨(1592,1598),[0]⟩,
  ⟨(1592,1625),[28]⟩,
  ⟨(1626,1632),[5]⟩,
  ⟨(1731,1732),[9]⟩,
  ⟨(1834,1870),[17]⟩,
  ⟨(1860,1892),[6]⟩,
  ⟨(1897,1898),[22]⟩,
  ⟨(2059,2062),[11]⟩,
  ⟨(2078,2108),[16]⟩,
  ⟨(2099,2142),[10]⟩,
  ⟨(2106,2110),[15]⟩,
  ⟨(2108,2142),[18]⟩,
  ⟨(2129,2130),[24]⟩,
  ⟨(2164,2200),[4]⟩,
  ⟨(2167,2172),[13]⟩,
  ⟨(2403,2406),[12]⟩,
  ⟨(2436,2441),[23]⟩,
  ⟨(2514,2520),[20]⟩,
  ⟨(2537,2540),[26]⟩,
  ⟨(2541,2542),[27]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1127
