module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R465
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 278), (294, 294), (282, 282), (262, 263), (317, 318), (321, 322), (309, 310), (301, 302), (309, 310), (301, 302), (325, 326), (341, 341)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1200),[3]⟩,
  ⟨(1214,1216),[1]⟩,
  ⟨(1220,1224),[26]⟩,
  ⟨(1229,1232),[8]⟩,
  ⟨(1424,1427),[18]⟩,
  ⟨(1440,1443),[7]⟩,
  ⟨(1456,1459),[14]⟩,
  ⟨(1526,1531),[16]⟩,
  ⟨(1527,1529),[0]⟩,
  ⟨(1551,1553),[2]⟩,
  ⟨(1597,1601),[6, 25]⟩,
  ⟨(1809,1812),[10]⟩,
  ⟨(1816,1820),[22]⟩,
  ⟨(1824,1828),[5]⟩,
  ⟨(1831,1836),[19]⟩,
  ⟨(2074,2079),[11]⟩,
  ⟨(2082,2087),[20]⟩,
  ⟨(2098,2103),[9]⟩,
  ⟨(2129,2133),[27]⟩,
  ⟨(2144,2151),[12]⟩,
  ⟨(2153,2157),[28]⟩,
  ⟨(2161,2165),[4, 23]⟩,
  ⟨(2411,2416),[21]⟩,
  ⟨(2419,2424),[13, 17]⟩,
  ⟨(2427,2432),[15]⟩,
  ⟨(2442,2448),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R465
