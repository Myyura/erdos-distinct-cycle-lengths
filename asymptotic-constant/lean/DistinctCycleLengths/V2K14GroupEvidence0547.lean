module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R547
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 312), (313, 315), (376, 377), (279, 277), (308, 310), (255, 254), (323, 323), (275, 273), (291, 289), (288, 290), (299, 299), (307, 305)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1175,1177),[26]⟩,
  ⟨(1181,1185),[8]⟩,
  ⟨(1232,1236),[1, 3]⟩,
  ⟨(1413,1416),[16]⟩,
  ⟨(1420,1427),[25]⟩,
  ⟨(1431,1434),[14]⟩,
  ⟨(1471,1472),[6]⟩,
  ⟨(1529,1530),[18]⟩,
  ⟨(1578,1581),[7]⟩,
  ⟨(1618,1619),[2]⟩,
  ⟨(1626,1627),[0]⟩,
  ⟨(1778,1780),[19]⟩,
  ⟨(1797,1801),[10]⟩,
  ⟨(1831,1833),[22]⟩,
  ⟨(1838,1842),[5]⟩,
  ⟨(2042,2043),[12]⟩,
  ⟨(2058,2061),[23]⟩,
  ⟨(2060,2061),[11]⟩,
  ⟨(2106,2109),[4]⟩,
  ⟨(2138,2141),[20]⟩,
  ⟨(2148,2149),[28]⟩,
  ⟨(2156,2157),[27]⟩,
  ⟨(2189,2190),[9]⟩,
  ⟨(2394,2396),[21]⟩,
  ⟨(2403,2407),[13]⟩,
  ⟨(2420,2426),[17]⟩,
  ⟨(2434,2436),[15]⟩,
  ⟨(2437,2439),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R547
