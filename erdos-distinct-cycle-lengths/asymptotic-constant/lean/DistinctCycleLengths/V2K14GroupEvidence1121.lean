module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1121
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 271), (332, 333), (277, 275), (277, 275), (132, 135), (277, 275), (289, 287), (351, 343), (346, 362), (370, 367), (263, 259), (277, 283)]
def word : Nat → Nat := fun i => (masks0_106[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(947,958),[14]⟩,
  ⟨(979,988),[13]⟩,
  ⟨(1104,1106),[0, 2]⟩,
  ⟨(1385,1388),[3]⟩,
  ⟨(1395,1402),[21]⟩,
  ⟨(1509,1514),[15]⟩,
  ⟨(1559,1574),[12]⟩,
  ⟨(1627,1639),[9]⟩,
  ⟨(1642,1658),[1]⟩,
  ⟨(1651,1663),[7]⟩,
  ⟨(1653,1675),[8]⟩,
  ⟨(1666,1682),[17, 19]⟩,
  ⟨(1678,1684),[18]⟩,
  ⟨(1920,1921),[23]⟩,
  ⟨(1923,1932),[24]⟩,
  ⟨(1927,1938),[5]⟩,
  ⟨(1939,1940),[4, 6]⟩,
  ⟨(1947,1956),[22]⟩,
  ⟨(2047,2066),[16]⟩,
  ⟨(2111,2112),[11]⟩,
  ⟨(2179,2193),[10]⟩,
  ⟨(2220,2234),[20]⟩,
  ⟨(2517,2519),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1121
