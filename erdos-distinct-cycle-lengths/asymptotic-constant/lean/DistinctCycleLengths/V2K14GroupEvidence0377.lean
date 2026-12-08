module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R377
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 311), (309, 311), (374, 375), (283, 281), (305, 307), (257, 256), (324, 324), (278, 276), (295, 293), (285, 287), (300, 300), (310, 308)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1182),[26]⟩,
  ⟨(1189,1193),[8]⟩,
  ⟨(1225,1229),[1, 3]⟩,
  ⟨(1420,1423),[16]⟩,
  ⟨(1433,1440),[25]⟩,
  ⟨(1435,1438),[14]⟩,
  ⟨(1475,1476),[6]⟩,
  ⟨(1530,1531),[18]⟩,
  ⟨(1584,1587),[7]⟩,
  ⟨(1617,1618),[2]⟩,
  ⟨(1624,1625),[0]⟩,
  ⟨(1783,1785),[19]⟩,
  ⟨(1804,1808),[10]⟩,
  ⟨(1832,1836),[5]⟩,
  ⟨(1835,1837),[22]⟩,
  ⟨(2048,2049),[12]⟩,
  ⟨(2062,2065),[23]⟩,
  ⟨(2063,2064),[11]⟩,
  ⟨(2101,2104),[4]⟩,
  ⟨(2134,2137),[20]⟩,
  ⟨(2150,2151),[28]⟩,
  ⟨(2157,2158),[27]⟩,
  ⟨(2190,2191),[9]⟩,
  ⟨(2398,2400),[21]⟩,
  ⟨(2411,2415),[13]⟩,
  ⟨(2431,2437),[17]⟩,
  ⟨(2438,2440),[15]⟩,
  ⟨(2442,2444),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R377
