module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1503
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 301), (288, 286), (321, 318), (295, 294), (302, 303), (289, 289), (328, 326), (302, 300), (269, 268), (313, 313), (312, 312), (365, 363)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1202,1203),[1]⟩,
  ⟨(1206,1211),[3]⟩,
  ⟨(1207,1212),[26]⟩,
  ⟨(1228,1231),[8]⟩,
  ⟨(1470,1475),[14]⟩,
  ⟨(1498,1500),[16]⟩,
  ⟨(1507,1514),[7]⟩,
  ⟨(1526,1532),[18]⟩,
  ⟨(1532,1537),[25]⟩,
  ⟨(1603,1607),[6]⟩,
  ⟨(1605,1614),[2]⟩,
  ⟨(1611,1617),[0]⟩,
  ⟨(1787,1797),[22]⟩,
  ⟨(1824,1830),[10]⟩,
  ⟨(1836,1838),[5]⟩,
  ⟨(1899,1905),[19]⟩,
  ⟨(2077,2083),[11]⟩,
  ⟨(2105,2108),[12]⟩,
  ⟨(2107,2115),[9]⟩,
  ⟨(2110,2116),[23]⟩,
  ⟨(2126,2133),[20]⟩,
  ⟨(2160,2170),[28]⟩,
  ⟨(2166,2173),[27]⟩,
  ⟨(2181,2186),[4]⟩,
  ⟨(2417,2424),[24]⟩,
  ⟨(2458,2465),[13]⟩,
  ⟨(2479,2490),[15]⟩,
  ⟨(2495,2504),[21]⟩,
  ⟨(2503,2513),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1503
