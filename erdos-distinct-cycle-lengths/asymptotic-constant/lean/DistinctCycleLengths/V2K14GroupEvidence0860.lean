module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R860
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (289, 290), (320, 320), (295, 295), (300, 301), (290, 291), (328, 329), (298, 299), (270, 270), (315, 315), (313, 314), (366, 366)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1206,1209),[1]⟩,
  ⟨(1211,1213),[26]⟩,
  ⟨(1214,1216),[3]⟩,
  ⟨(1231,1232),[8]⟩,
  ⟨(1476,1479),[14]⟩,
  ⟨(1496,1500),[16]⟩,
  ⟨(1517,1518),[7]⟩,
  ⟨(1532,1533),[18]⟩,
  ⟨(1537,1540),[25]⟩,
  ⟨(1612,1615),[6]⟩,
  ⟨(1616,1619),[2]⟩,
  ⟨(1618,1620),[0]⟩,
  ⟨(1795,1799),[22]⟩,
  ⟨(1837,1839),[10]⟩,
  ⟨(1842,1845),[5]⟩,
  ⟨(1902,1905),[19]⟩,
  ⟨(2091,2094),[11]⟩,
  ⟨(2111,2115),[12]⟩,
  ⟨(2115,2119),[9]⟩,
  ⟨(2117,2121),[23]⟩,
  ⟨(2130,2134),[20]⟩,
  ⟨(2171,2174),[28]⟩,
  ⟨(2173,2175),[27]⟩,
  ⟨(2192,2196),[4]⟩,
  ⟨(2423,2428),[24]⟩,
  ⟨(2473,2475),[13]⟩,
  ⟨(2486,2491),[15]⟩,
  ⟨(2508,2512),[21]⟩,
  ⟨(2514,2518),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R860
