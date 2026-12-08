module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1116
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 271), (321, 365), (276, 273), (264, 285), (162, 135), (288, 261), (264, 285), (352, 358), (321, 341), (345, 331), (276, 271), (293, 278)]
def word : Nat → Nat := fun i => (masks0_106[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(942,943),[13]⟩,
  ⟨(949,994),[14]⟩,
  ⟨(1095,1121),[2]⟩,
  ⟨(1107,1109),[0]⟩,
  ⟨(1363,1404),[21]⟩,
  ⟨(1365,1392),[3]⟩,
  ⟨(1496,1511),[12]⟩,
  ⟨(1506,1559),[15]⟩,
  ⟨(1608,1682),[7]⟩,
  ⟨(1629,1699),[17]⟩,
  ⟨(1637,1677),[8]⟩,
  ⟨(1644,1646),[1, 9]⟩,
  ⟨(1648,1704),[18]⟩,
  ⟨(1663,1665),[19]⟩,
  ⟨(1908,1943),[5]⟩,
  ⟨(1910,1951),[23]⟩,
  ⟨(1926,1949),[4]⟩,
  ⟨(1929,1956),[24]⟩,
  ⟨(1937,1938),[6]⟩,
  ⟨(1941,1944),[22]⟩,
  ⟨(2034,2047),[11]⟩,
  ⟨(2041,2098),[16]⟩,
  ⟨(2201,2207),[10]⟩,
  ⟨(2202,2244),[20]⟩,
  ⟨(2431,2499),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1116
