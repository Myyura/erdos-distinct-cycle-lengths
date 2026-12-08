module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1548
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(335, 335), (287, 289), (313, 311), (355, 354), (297, 297), (330, 330), (280, 282), (319, 320), (296, 296), (302, 303), (304, 306), (257, 256)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1197,1201),[26]⟩,
  ⟨(1203,1205),[8]⟩,
  ⟨(1223,1227),[1]⟩,
  ⟨(1232,1233),[3]⟩,
  ⟨(1441,1444),[2]⟩,
  ⟨(1473,1477),[6]⟩,
  ⟨(1481,1482),[0]⟩,
  ⟨(1506,1508),[25]⟩,
  ⟨(1578,1579),[7]⟩,
  ⟨(1605,1607),[16]⟩,
  ⟨(1623,1624),[18]⟩,
  ⟨(1626,1628),[14]⟩,
  ⟨(1810,1812),[19]⟩,
  ⟨(1825,1828),[22]⟩,
  ⟨(1834,1836),[10]⟩,
  ⟨(1881,1882),[5]⟩,
  ⟨(2078,2081),[28]⟩,
  ⟨(2088,2092),[4]⟩,
  ⟨(2118,2119),[27]⟩,
  ⟨(2121,2123),[23]⟩,
  ⟨(2132,2135),[9]⟩,
  ⟨(2164,2168),[12]⟩,
  ⟨(2177,2180),[20]⟩,
  ⟨(2185,2189),[11]⟩,
  ⟨(2438,2439),[15]⟩,
  ⟨(2439,2445),[21]⟩,
  ⟨(2474,2477),[24]⟩,
  ⟨(2491,2492),[13]⟩,
  ⟨(2493,2494),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1548
