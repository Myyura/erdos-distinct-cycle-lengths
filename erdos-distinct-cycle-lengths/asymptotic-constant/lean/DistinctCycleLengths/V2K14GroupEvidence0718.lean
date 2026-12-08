module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R718
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(327, 333), (269, 273), (282, 287), (311, 317), (282, 287), (346, 352), (280, 284), (328, 333), (266, 270), (320, 325), (328, 332), (317, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1196),[8]⟩,
  ⟨(1194,1212),[26]⟩,
  ⟨(1206,1225),[1]⟩,
  ⟨(1217,1237),[3]⟩,
  ⟨(1466,1491),[7]⟩,
  ⟨(1476,1498),[2]⟩,
  ⟨(1488,1513),[0]⟩,
  ⟨(1568,1595),[18]⟩,
  ⟨(1581,1608),[14]⟩,
  ⟨(1585,1609),[25]⟩,
  ⟨(1591,1615),[6]⟩,
  ⟨(1595,1621),[16]⟩,
  ⟨(1771,1799),[22]⟩,
  ⟨(1818,1847),[10]⟩,
  ⟨(1838,1868),[19]⟩,
  ⟨(1885,1916),[5]⟩,
  ⟨(2018,2050),[9]⟩,
  ⟨(2110,2142),[28]⟩,
  ⟨(2119,2154),[11]⟩,
  ⟨(2120,2154),[20]⟩,
  ⟨(2122,2157),[27]⟩,
  ⟨(2133,2167),[12]⟩,
  ⟨(2135,2170),[23]⟩,
  ⟨(2141,2176),[4]⟩,
  ⟨(2415,2455),[15]⟩,
  ⟨(2439,2478),[24]⟩,
  ⟨(2480,2519),[21]⟩,
  ⟨(2497,2538),[13]⟩,
  ⟨(2519,2560),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R718
