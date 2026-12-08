module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1033
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(268, 269), (268, 269), (292, 293), (340, 329), (268, 269), (345, 344), (268, 269), (268, 269), (268, 269), (273, 269), (263, 269), (268, 269), (268, 269), (292, 293), (292, 293)]
def word : Nat → Nat := fun i => (masks0_118[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1120,1124),[6]⟩,
  ⟨(1160,1168),[0, 7]⟩,
  ⟨(1168,1175),[14]⟩,
  ⟨(1175,1178),[28]⟩,
  ⟨(1632,1638),[1, 4, 11, 38, 46, 51]⟩,
  ⟨(1656,1662),[8, 40]⟩,
  ⟨(1674,1680),[3, 45]⟩,
  ⟨(1680,1689),[23]⟩,
  ⟨(1689,1690),[26]⟩,
  ⟨(1698,1704),[5]⟩,
  ⟨(1713,1714),[30]⟩,
  ⟨(1749,1752),[19]⟩,
  ⟨(2192,2200),[13, 42]⟩,
  ⟨(2216,2224),[10, 44]⟩,
  ⟨(2236,2240),[47]⟩,
  ⟨(2240,2251),[20]⟩,
  ⟨(2260,2264),[2, 9, 12, 39, 43, 52]⟩,
  ⟨(2264,2275),[15, 18, 22]⟩,
  ⟨(2274,2275),[32, 34, 36]⟩,
  ⟨(2287,2298),[29]⟩,
  ⟨(2311,2312),[17, 21, 24]⟩,
  ⟨(2311,2322),[27, 31, 33]⟩,
  ⟨(2680,2690),[49]⟩,
  ⟨(2728,2738),[48]⟩,
  ⟨(2774,2776),[41, 50]⟩,
  ⟨(2776,2789),[25]⟩,
  ⟨(2786,2789),[35]⟩,
  ⟨(2896,2897),[16]⟩,
  ⟨(2897,2906),[37]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1033
