module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1026
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 270), (296, 291), (265, 261), (297, 292), (310, 329), (351, 345), (302, 298), (329, 324), (292, 288), (280, 323), (332, 327), (326, 321)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1220),[3]⟩,
  ⟨(1203,1233),[26]⟩,
  ⟨(1213,1217),[1]⟩,
  ⟨(1225,1230),[8]⟩,
  ⟨(1409,1431),[7]⟩,
  ⟨(1446,1470),[18]⟩,
  ⟨(1478,1479),[0]⟩,
  ⟨(1498,1521),[2]⟩,
  ⟨(1522,1548),[14]⟩,
  ⟨(1591,1614),[6]⟩,
  ⟨(1605,1630),[25]⟩,
  ⟨(1617,1619),[16]⟩,
  ⟨(1789,1818),[10]⟩,
  ⟨(1807,1835),[22]⟩,
  ⟨(1813,1855),[5]⟩,
  ⟨(1844,1887),[19]⟩,
  ⟨(2077,2116),[27]⟩,
  ⟨(2086,2094),[9]⟩,
  ⟨(2093,2107),[11]⟩,
  ⟨(2109,2147),[20]⟩,
  ⟨(2120,2135),[28]⟩,
  ⟨(2140,2177),[4]⟩,
  ⟨(2164,2202),[12]⟩,
  ⟨(2168,2179),[23]⟩,
  ⟨(2418,2427),[13]⟩,
  ⟨(2437,2446),[21]⟩,
  ⟨(2438,2477),[17]⟩,
  ⟨(2442,2456),[24]⟩,
  ⟨(2461,2476),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1026
