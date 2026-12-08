module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R615
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(349, 352), (304, 307), (332, 332), (307, 309), (279, 282), (303, 300), (315, 314), (295, 291), (301, 300), (296, 299), (273, 274), (335, 338)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1207),[26]⟩,
  ⟨(1205,1215),[1]⟩,
  ⟨(1222,1229),[8]⟩,
  ⟨(1235,1238),[3]⟩,
  ⟨(1456,1457),[16]⟩,
  ⟨(1503,1507),[25]⟩,
  ⟨(1522,1525),[6]⟩,
  ⟨(1558,1559),[14]⟩,
  ⟨(1559,1565),[2]⟩,
  ⟨(1579,1583),[18]⟩,
  ⟨(1604,1607),[7]⟩,
  ⟨(1610,1618),[0]⟩,
  ⟨(1827,1833),[19]⟩,
  ⟨(1832,1839),[5]⟩,
  ⟨(1844,1850),[22]⟩,
  ⟨(1869,1880),[10]⟩,
  ⟨(2074,2078),[12]⟩,
  ⟨(2086,2094),[20]⟩,
  ⟨(2111,2118),[9]⟩,
  ⟨(2136,2141),[28]⟩,
  ⟨(2166,2170),[23]⟩,
  ⟨(2175,2181),[11]⟩,
  ⟨(2181,2192),[4]⟩,
  ⟨(2187,2194),[27]⟩,
  ⟨(2445,2447),[24]⟩,
  ⟨(2470,2473),[15]⟩,
  ⟨(2474,2484),[21]⟩,
  ⟨(2496,2504),[13]⟩,
  ⟨(2509,2510),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R615
