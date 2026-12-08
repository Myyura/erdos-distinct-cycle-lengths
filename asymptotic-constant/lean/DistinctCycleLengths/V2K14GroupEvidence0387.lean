module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R387
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 308), (296, 299), (308, 305), (360, 358), (269, 271), (328, 332), (285, 284), (321, 324), (302, 304), (296, 299), (341, 341), (276, 276)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1211),[26]⟩,
  ⟨(1207,1209),[8]⟩,
  ⟨(1214,1219),[1]⟩,
  ⟨(1228,1235),[3]⟩,
  ⟨(1444,1446),[0]⟩,
  ⟨(1505,1506),[2]⟩,
  ⟨(1526,1532),[6]⟩,
  ⟨(1559,1563),[7]⟩,
  ⟨(1568,1577),[25]⟩,
  ⟨(1593,1594),[18]⟩,
  ⟨(1613,1621),[14]⟩,
  ⟨(1619,1626),[16]⟩,
  ⟨(1807,1812),[19]⟩,
  ⟨(1840,1848),[22]⟩,
  ⟨(1850,1856),[5]⟩,
  ⟨(1883,1886),[10]⟩,
  ⟨(2058,2069),[4]⟩,
  ⟨(2080,2087),[27]⟩,
  ⟨(2100,2114),[23]⟩,
  ⟨(2140,2148),[28]⟩,
  ⟨(2161,2162),[9]⟩,
  ⟨(2175,2184),[11]⟩,
  ⟨(2181,2189),[12]⟩,
  ⟨(2191,2197),[20]⟩,
  ⟨(2443,2449),[15]⟩,
  ⟨(2462,2469),[24]⟩,
  ⟨(2483,2489),[21]⟩,
  ⟨(2519,2523),[13]⟩,
  ⟨(2527,2528),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R387
