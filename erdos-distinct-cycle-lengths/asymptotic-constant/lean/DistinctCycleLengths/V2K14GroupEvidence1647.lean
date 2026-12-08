module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1647
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 297), (290, 287), (359, 356), (321, 326), (269, 274), (248, 241), (326, 328), (288, 290), (307, 312), (274, 276), (299, 292), (327, 327)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1150,1158),[1]⟩,
  ⟨(1160,1171),[3]⟩,
  ⟨(1195,1206),[26]⟩,
  ⟨(1224,1239),[8]⟩,
  ⟨(1423,1425),[16]⟩,
  ⟨(1441,1447),[14]⟩,
  ⟨(1462,1469),[25]⟩,
  ⟨(1464,1474),[6]⟩,
  ⟨(1542,1545),[18]⟩,
  ⟨(1581,1582),[0]⟩,
  ⟨(1590,1601),[2]⟩,
  ⟨(1613,1619),[7]⟩,
  ⟨(1736,1749),[5]⟩,
  ⟨(1805,1821),[19]⟩,
  ⟨(1814,1818),[22]⟩,
  ⟨(1841,1844),[10]⟩,
  ⟨(2028,2029),[23]⟩,
  ⟨(2030,2034),[4]⟩,
  ⟨(2044,2049),[12]⟩,
  ⟨(2066,2067),[11]⟩,
  ⟨(2100,2101),[20]⟩,
  ⟨(2124,2132),[27]⟩,
  ⟨(2140,2144),[28]⟩,
  ⟨(2171,2175),[9]⟩,
  ⟨(2390,2396),[24]⟩,
  ⟨(2423,2425),[21]⟩,
  ⟨(2427,2435),[13]⟩,
  ⟨(2428,2429),[15]⟩,
  ⟨(2457,2468),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1647
