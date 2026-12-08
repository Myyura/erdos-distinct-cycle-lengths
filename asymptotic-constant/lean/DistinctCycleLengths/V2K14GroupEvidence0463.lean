module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R463
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 278), (293, 294), (281, 282), (262, 263), (317, 318), (340, 341), (301, 302), (301, 302), (309, 310), (321, 322), (325, 326), (309, 310)]
def word : Nat → Nat := fun i => (masks0_72[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1201,1205),[19]⟩,
  ⟨(1212,1216),[1]⟩,
  ⟨(1220,1224),[23]⟩,
  ⟨(1223,1227),[0]⟩,
  ⟨(1422,1427),[15]⟩,
  ⟨(1438,1443),[8]⟩,
  ⟨(1481,1486),[7]⟩,
  ⟨(1497,1502),[3]⟩,
  ⟨(1521,1526),[5]⟩,
  ⟨(1553,1558),[9]⟩,
  ⟨(1596,1601),[6, 27]⟩,
  ⟨(1779,1785),[20]⟩,
  ⟨(1819,1825),[12]⟩,
  ⟨(1825,1831),[22]⟩,
  ⟨(1849,1855),[2]⟩,
  ⟨(2080,2087),[17]⟩,
  ⟨(2083,2090),[16]⟩,
  ⟨(2096,2103),[10]⟩,
  ⟨(2115,2122),[26]⟩,
  ⟨(2139,2146),[28]⟩,
  ⟨(2155,2162),[18]⟩,
  ⟨(2158,2165),[4, 25]⟩,
  ⟨(2397,2405),[14]⟩,
  ⟨(2416,2424),[13, 21]⟩,
  ⟨(2424,2432),[11]⟩,
  ⟨(2451,2459),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R463
