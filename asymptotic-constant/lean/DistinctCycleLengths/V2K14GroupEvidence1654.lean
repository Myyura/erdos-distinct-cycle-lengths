module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1654
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(262, 263), (351, 394), (288, 267), (271, 276), (142, 129), (271, 280), (271, 288), (349, 391), (337, 319), (343, 318), (264, 268), (293, 286)]
def word : Nat → Nat := fun i => (masks0_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(905,944),[13]⟩,
  ⟨(962,1048),[14]⟩,
  ⟨(1092,1114),[0]⟩,
  ⟨(1099,1122),[2]⟩,
  ⟨(1370,1403),[21]⟩,
  ⟨(1388,1395),[3]⟩,
  ⟨(1491,1515),[12]⟩,
  ⟨(1552,1614),[15]⟩,
  ⟨(1627,1642),[1]⟩,
  ⟨(1634,1669),[7]⟩,
  ⟨(1640,1670),[19]⟩,
  ⟨(1648,1655),[17]⟩,
  ⟨(1653,1657),[9]⟩,
  ⟨(1669,1680),[18]⟩,
  ⟨(1682,1683),[8]⟩,
  ⟨(1904,1936),[5]⟩,
  ⟨(1913,1917),[23]⟩,
  ⟨(1927,1949),[24]⟩,
  ⟨(1933,1946),[4]⟩,
  ⟨(1942,1943),[22]⟩,
  ⟨(1950,1952),[6]⟩,
  ⟨(2011,2043),[11]⟩,
  ⟨(2065,2164),[16]⟩,
  ⟨(2191,2215),[10]⟩,
  ⟨(2210,2212),[20]⟩,
  ⟨(2481,2533),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1654
