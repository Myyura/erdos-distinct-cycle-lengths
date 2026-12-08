module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1514
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 289), (294, 290), (316, 319), (281, 280), (303, 309), (290, 294), (356, 351), (258, 254), (293, 295), (309, 315), (330, 341), (311, 318)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1202),[8]⟩,
  ⟨(1209,1218),[3]⟩,
  ⟨(1215,1216),[26]⟩,
  ⟨(1229,1244),[1]⟩,
  ⟨(1407,1440),[14]⟩,
  ⟨(1457,1481),[18]⟩,
  ⟨(1462,1478),[16]⟩,
  ⟨(1482,1502),[25]⟩,
  ⟨(1534,1563),[7]⟩,
  ⟨(1586,1603),[0]⟩,
  ⟨(1596,1619),[6]⟩,
  ⟨(1607,1619),[2]⟩,
  ⟨(1803,1807),[22]⟩,
  ⟨(1813,1826),[10]⟩,
  ⟨(1818,1827),[19]⟩,
  ⟨(1865,1867),[5]⟩,
  ⟨(2049,2066),[23]⟩,
  ⟨(2091,2108),[20]⟩,
  ⟨(2099,2107),[27]⟩,
  ⟨(2111,2132),[28]⟩,
  ⟨(2114,2140),[11]⟩,
  ⟨(2162,2185),[12]⟩,
  ⟨(2166,2180),[4]⟩,
  ⟨(2173,2185),[9]⟩,
  ⟨(2409,2415),[15]⟩,
  ⟨(2438,2456),[21]⟩,
  ⟨(2446,2459),[17]⟩,
  ⟨(2447,2451),[13]⟩,
  ⟨(2452,2463),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1514
