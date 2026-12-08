module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R403
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(323, 321), (255, 253), (274, 278), (286, 282), (322, 326), (334, 335), (305, 307), (321, 320), (299, 297), (315, 313), (315, 318), (330, 334)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1179),[3]⟩,
  ⟨(1215,1218),[1]⟩,
  ⟨(1237,1239),[8]⟩,
  ⟨(1237,1240),[26]⟩,
  ⟨(1479,1490),[2]⟩,
  ⟨(1485,1487),[7]⟩,
  ⟨(1511,1519),[14]⟩,
  ⟨(1514,1519),[18]⟩,
  ⟨(1554,1566),[0]⟩,
  ⟨(1578,1581),[16]⟩,
  ⟨(1599,1604),[25]⟩,
  ⟨(1599,1607),[6]⟩,
  ⟨(1788,1790),[22]⟩,
  ⟨(1805,1808),[10]⟩,
  ⟨(1879,1882),[19]⟩,
  ⟨(1883,1891),[5]⟩,
  ⟨(2056,2061),[9]⟩,
  ⟨(2088,2090),[20]⟩,
  ⟨(2108,2117),[11]⟩,
  ⟨(2109,2113),[28]⟩,
  ⟨(2176,2178),[12]⟩,
  ⟨(2184,2186),[23]⟩,
  ⟨(2184,2189),[4, 27]⟩,
  ⟨(2427,2435),[15]⟩,
  ⟨(2448,2450),[21]⟩,
  ⟨(2476,2478),[13]⟩,
  ⟨(2488,2495),[17]⟩,
  ⟨(2493,2502),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R403
