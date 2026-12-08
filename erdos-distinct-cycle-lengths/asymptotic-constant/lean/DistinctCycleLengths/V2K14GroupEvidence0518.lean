module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R518
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(323, 321), (288, 288), (303, 305), (306, 309), (265, 268), (279, 276), (342, 346), (275, 276), (283, 284), (298, 301), (340, 338), (356, 358)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1170),[3]⟩,
  ⟨(1198,1207),[26]⟩,
  ⟨(1210,1219),[8]⟩,
  ⟨(1215,1216),[1]⟩,
  ⟨(1465,1467),[16]⟩,
  ⟨(1470,1471),[14]⟩,
  ⟨(1505,1512),[18]⟩,
  ⟨(1532,1533),[25]⟩,
  ⟨(1557,1565),[7]⟩,
  ⟨(1589,1598),[0]⟩,
  ⟨(1615,1619),[6]⟩,
  ⟨(1629,1635),[2]⟩,
  ⟨(1770,1775),[22]⟩,
  ⟨(1808,1809),[5]⟩,
  ⟨(1842,1858),[19]⟩,
  ⟨(1896,1898),[10]⟩,
  ⟨(2069,2071),[23]⟩,
  ⟨(2075,2085),[20]⟩,
  ⟨(2103,2113),[27]⟩,
  ⟨(2113,2122),[12]⟩,
  ⟨(2119,2125),[11]⟩,
  ⟨(2127,2138),[9]⟩,
  ⟨(2143,2150),[28]⟩,
  ⟨(2151,2158),[4]⟩,
  ⟨(2410,2414),[24]⟩,
  ⟨(2414,2426),[15]⟩,
  ⟨(2488,2492),[13]⟩,
  ⟨(2524,2529),[17]⟩,
  ⟨(2528,2537),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R518
