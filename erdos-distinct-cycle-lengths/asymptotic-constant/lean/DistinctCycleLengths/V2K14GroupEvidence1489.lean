module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1489
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(367, 357), (250, 255), (262, 251), (338, 341), (326, 329), (311, 315), (324, 326), (294, 284), (327, 328), (304, 286), (326, 346), (273, 280)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1213,1236),[26]⟩,
  ⟨(1217,1228),[0]⟩,
  ⟨(1227,1238),[6]⟩,
  ⟨(1237,1249),[15]⟩,
  ⟨(1422,1447),[2]⟩,
  ⟨(1433,1451),[3]⟩,
  ⟨(1444,1457),[22]⟩,
  ⟨(1580,1602),[1]⟩,
  ⟨(1588,1604),[8]⟩,
  ⟨(1595,1615),[17]⟩,
  ⟨(1603,1618),[7]⟩,
  ⟨(1621,1630),[13]⟩,
  ⟨(1740,1743),[16]⟩,
  ⟨(1855,1879),[25]⟩,
  ⟨(1882,1897),[11]⟩,
  ⟨(1895,1909),[5]⟩,
  ⟨(2030,2036),[28]⟩,
  ⟨(2148,2155),[4]⟩,
  ⟨(2159,2161),[23]⟩,
  ⟨(2160,2200),[19]⟩,
  ⟨(2161,2170),[20]⟩,
  ⟨(2171,2174),[18]⟩,
  ⟨(2185,2194),[27]⟩,
  ⟨(2189,2197),[14]⟩,
  ⟨(2385,2391),[12]⟩,
  ⟨(2418,2424),[21]⟩,
  ⟨(2464,2491),[9]⟩,
  ⟨(2516,2548),[10]⟩,
  ⟨(2536,2537),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1489
