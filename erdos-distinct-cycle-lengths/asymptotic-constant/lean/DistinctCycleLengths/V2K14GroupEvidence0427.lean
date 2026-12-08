module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R427
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(347, 343), (240, 240), (266, 269), (339, 337), (269, 266), (375, 371), (251, 249), (329, 328), (244, 246), (335, 333), (305, 309), (349, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1156,1159),[26]⟩,
  ⟨(1158,1161),[1]⟩,
  ⟨(1195,1201),[8]⟩,
  ⟨(1213,1216),[3]⟩,
  ⟨(1411,1413),[2]⟩,
  ⟨(1444,1447),[7]⟩,
  ⟨(1473,1482),[0]⟩,
  ⟨(1600,1602),[25]⟩,
  ⟨(1608,1615),[6]⟩,
  ⟨(1610,1616),[18]⟩,
  ⟨(1611,1617),[16]⟩,
  ⟨(1619,1630),[14]⟩,
  ⟨(1703,1705),[22]⟩,
  ⟨(1821,1824),[10]⟩,
  ⟨(1859,1872),[19]⟩,
  ⟨(1891,1897),[5]⟩,
  ⟨(1914,1916),[9]⟩,
  ⟨(2068,2071),[28]⟩,
  ⟨(2082,2083),[20]⟩,
  ⟨(2111,2118),[12]⟩,
  ⟨(2119,2131),[11]⟩,
  ⟨(2131,2139),[27]⟩,
  ⟨(2140,2153),[23]⟩,
  ⟨(2148,2166),[4]⟩,
  ⟨(2381,2386),[24]⟩,
  ⟨(2406,2418),[15]⟩,
  ⟨(2485,2495),[21]⟩,
  ⟨(2552,2561),[17]⟩,
  ⟨(2554,2560),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R427
