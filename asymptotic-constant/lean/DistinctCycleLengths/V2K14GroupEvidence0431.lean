module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R431
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 313), (274, 273), (302, 301), (289, 289), (296, 297), (324, 326), (303, 305), (352, 352), (264, 265), (292, 293), (327, 328), (322, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1173),[8]⟩,
  ⟨(1192,1193),[3]⟩,
  ⟨(1209,1211),[1]⟩,
  ⟨(1211,1215),[26]⟩,
  ⟨(1470,1473),[7]⟩,
  ⟨(1528,1529),[2]⟩,
  ⟨(1535,1538),[0]⟩,
  ⟨(1547,1548),[18]⟩,
  ⟨(1551,1553),[14]⟩,
  ⟨(1568,1574),[6]⟩,
  ⟨(1588,1592),[16]⟩,
  ⟨(1589,1593),[25]⟩,
  ⟨(1788,1790),[10]⟩,
  ⟨(1819,1822),[22]⟩,
  ⟨(1853,1858),[5]⟩,
  ⟨(1854,1858),[19]⟩,
  ⟨(2055,2058),[9]⟩,
  ⟨(2058,2064),[11]⟩,
  ⟨(2095,2103),[12]⟩,
  ⟨(2123,2129),[4]⟩,
  ⟨(2132,2133),[20]⟩,
  ⟨(2133,2134),[28]⟩,
  ⟨(2140,2143),[27]⟩,
  ⟨(2144,2148),[23]⟩,
  ⟨(2432,2437),[13]⟩,
  ⟨(2462,2465),[15]⟩,
  ⟨(2471,2475),[21]⟩,
  ⟨(2480,2487),[24]⟩,
  ⟨(2531,2536),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R431
