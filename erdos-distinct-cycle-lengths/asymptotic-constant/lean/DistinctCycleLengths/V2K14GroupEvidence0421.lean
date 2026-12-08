module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R421
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (277, 276), (319, 316), (297, 296), (306, 307), (303, 307), (352, 355), (269, 268), (296, 299), (290, 291), (328, 331), (352, 352)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1190),[3]⟩,
  ⟨(1207,1213),[26]⟩,
  ⟨(1209,1213),[1]⟩,
  ⟨(1251,1254),[8]⟩,
  ⟨(1444,1446),[14]⟩,
  ⟨(1470,1473),[18]⟩,
  ⟨(1503,1509),[16]⟩,
  ⟨(1548,1557),[25]⟩,
  ⟨(1562,1565),[7]⟩,
  ⟨(1625,1636),[6]⟩,
  ⟨(1627,1629),[0]⟩,
  ⟨(1628,1630),[2]⟩,
  ⟨(1816,1821),[22]⟩,
  ⟨(1844,1851),[5]⟩,
  ⟨(1848,1853),[10]⟩,
  ⟨(1866,1869),[19]⟩,
  ⟨(2085,2086),[20]⟩,
  ⟨(2101,2108),[23]⟩,
  ⟨(2113,2123),[11]⟩,
  ⟨(2130,2132),[27]⟩,
  ⟨(2131,2133),[28]⟩,
  ⟨(2172,2186),[12]⟩,
  ⟨(2175,2180),[9]⟩,
  ⟨(2178,2187),[4]⟩,
  ⟨(2463,2468),[21]⟩,
  ⟨(2471,2482),[24]⟩,
  ⟨(2475,2477),[15]⟩,
  ⟨(2483,2491),[13]⟩,
  ⟨(2518,2524),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R421
