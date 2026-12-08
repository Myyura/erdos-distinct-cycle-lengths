module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R407
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(324, 320), (316, 320), (339, 342), (353, 354), (305, 306), (285, 282), (343, 342), (351, 350), (257, 254), (258, 260), (266, 264), (295, 294)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1204),[3]⟩,
  ⟨(1206,1209),[26]⟩,
  ⟨(1208,1210),[8]⟩,
  ⟨(1210,1211),[1]⟩,
  ⟨(1442,1447),[6]⟩,
  ⟨(1444,1454),[25]⟩,
  ⟨(1556,1560),[16]⟩,
  ⟨(1559,1562),[2]⟩,
  ⟨(1604,1606),[0]⟩,
  ⟨(1612,1616),[7]⟩,
  ⟨(1625,1626),[18]⟩,
  ⟨(1626,1629),[14]⟩,
  ⟨(1774,1777),[5]⟩,
  ⟨(1806,1811),[10]⟩,
  ⟨(1890,1891),[22]⟩,
  ⟨(1905,1906),[19]⟩,
  ⟨(2062,2067),[12]⟩,
  ⟨(2082,2084),[28]⟩,
  ⟨(2124,2126),[4]⟩,
  ⟨(2126,2129),[27]⟩,
  ⟨(2126,2133),[23]⟩,
  ⟨(2132,2136),[11]⟩,
  ⟨(2179,2182),[9]⟩,
  ⟨(2188,2196),[20]⟩,
  ⟨(2370,2377),[13]⟩,
  ⟨(2460,2470),[24]⟩,
  ⟨(2504,2506),[21]⟩,
  ⟨(2548,2556),[17]⟩,
  ⟨(2587,2590),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R407
