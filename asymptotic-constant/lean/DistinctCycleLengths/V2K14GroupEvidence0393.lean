module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R393
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(286, 284), (265, 264), (342, 342), (305, 301), (299, 299), (286, 284), (338, 341), (302, 300), (257, 253), (311, 311), (309, 310), (332, 336)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1157,1159),[1]⟩,
  ⟨(1189,1193),[8]⟩,
  ⟨(1201,1204),[3]⟩,
  ⟨(1205,1208),[26]⟩,
  ⟨(1433,1444),[14]⟩,
  ⟨(1483,1486),[25]⟩,
  ⟨(1494,1501),[16]⟩,
  ⟨(1521,1528),[7]⟩,
  ⟨(1538,1546),[18]⟩,
  ⟨(1576,1582),[6]⟩,
  ⟨(1586,1593),[2]⟩,
  ⟨(1597,1602),[0]⟩,
  ⟨(1748,1754),[10]⟩,
  ⟨(1784,1790),[22]⟩,
  ⟨(1830,1833),[5]⟩,
  ⟨(1887,1888),[19]⟩,
  ⟨(2020,2027),[23]⟩,
  ⟨(2038,2048),[11]⟩,
  ⟨(2099,2105),[12]⟩,
  ⟨(2110,2115),[9]⟩,
  ⟨(2116,2118),[28]⟩,
  ⟨(2117,2119),[4]⟩,
  ⟨(2125,2129),[27]⟩,
  ⟨(2127,2133),[20]⟩,
  ⟨(2413,2419),[24]⟩,
  ⟨(2421,2428),[13]⟩,
  ⟨(2447,2448),[21]⟩,
  ⟨(2467,2469),[15]⟩,
  ⟨(2498,2500),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R393
