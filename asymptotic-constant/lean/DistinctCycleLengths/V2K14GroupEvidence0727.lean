module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R727
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (322, 322), (288, 289), (328, 329), (284, 285), (300, 301), (286, 286), (297, 298), (326, 326), (318, 318), (283, 283), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1178),[0]⟩,
  ⟨(1209,1211),[22]⟩,
  ⟨(1221,1223),[9]⟩,
  ⟨(1228,1230),[3]⟩,
  ⟨(1439,1440),[2]⟩,
  ⟨(1447,1448),[6]⟩,
  ⟨(1484,1485),[28]⟩,
  ⟨(1487,1490),[19]⟩,
  ⟨(1519,1520),[1]⟩,
  ⟨(1575,1578),[18]⟩,
  ⟨(1591,1594),[14]⟩,
  ⟨(1606,1607),[7]⟩,
  ⟨(1778,1782),[16]⟩,
  ⟨(1828,1830),[4]⟩,
  ⟨(1829,1831),[10]⟩,
  ⟨(1837,1839),[25]⟩,
  ⟨(2076,2079),[24]⟩,
  ⟨(2079,2084),[15]⟩,
  ⟨(2094,2097),[8]⟩,
  ⟨(2102,2105),[12]⟩,
  ⟨(2103,2106),[5]⟩,
  ⟨(2140,2143),[27]⟩,
  ⟨(2156,2159),[23]⟩,
  ⟨(2190,2193),[11]⟩,
  ⟨(2386,2390),[17]⟩,
  ⟨(2406,2410),[20]⟩,
  ⟨(2437,2439),[26]⟩,
  ⟨(2438,2440),[21]⟩,
  ⟨(2481,2483),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R727
