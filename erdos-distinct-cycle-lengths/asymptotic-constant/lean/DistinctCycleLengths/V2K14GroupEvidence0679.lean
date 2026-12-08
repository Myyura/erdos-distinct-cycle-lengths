module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R679
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 301), (346, 344), (307, 307), (291, 299), (252, 252), (291, 283), (326, 328), (287, 295), (244, 250), (287, 281), (311, 309), (283, 287)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1160),[22]⟩,
  ⟨(1168,1176),[20]⟩,
  ⟨(1176,1194),[0]⟩,
  ⟨(1178,1180),[3]⟩,
  ⟨(1180,1188),[1]⟩,
  ⟨(1184,1188),[7]⟩,
  ⟨(1648,1652),[11]⟩,
  ⟨(1668,1692),[24]⟩,
  ⟨(1674,1676),[10]⟩,
  ⟨(1696,1714),[23]⟩,
  ⟨(1734,1738),[18]⟩,
  ⟨(1738,1742),[13]⟩,
  ⟨(1750,1764),[8]⟩,
  ⟨(1750,1780),[21]⟩,
  ⟨(1766,1770),[4]⟩,
  ⟨(1774,1784),[2]⟩,
  ⟨(1782,1784),[16]⟩,
  ⟨(1782,1786),[26]⟩,
  ⟨(1836,1850),[14]⟩,
  ⟨(1840,1844),[15]⟩,
  ⟨(1856,1860),[6]⟩,
  ⟨(1856,1862),[5]⟩,
  ⟨(2328,2334),[19]⟩,
  ⟨(2340,2356),[25]⟩,
  ⟨(2344,2366),[27]⟩,
  ⟨(2348,2354),[9]⟩,
  ⟨(2352,2358),[12]⟩,
  ⟨(2368,2376),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R679
