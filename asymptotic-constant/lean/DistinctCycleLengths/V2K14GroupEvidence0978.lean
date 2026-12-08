module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R978
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(263, 271), (357, 401), (288, 273), (276, 273), (137, 135), (276, 273), (276, 273), (345, 377), (333, 305), (345, 329), (263, 271), (287, 295)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(905,941),[13]⟩,
  ⟨(965,1049),[14]⟩,
  ⟨(1102,1112),[2]⟩,
  ⟨(1112,1114),[0]⟩,
  ⟨(1379,1387),[17]⟩,
  ⟨(1387,1391),[7]⟩,
  ⟨(1475,1517),[12]⟩,
  ⟨(1553,1619),[15]⟩,
  ⟨(1630,1634),[23]⟩,
  ⟨(1634,1642),[1, 21]⟩,
  ⟨(1654,1658),[22]⟩,
  ⟨(1654,1682),[3]⟩,
  ⟨(1666,1682),[5]⟩,
  ⟨(1690,1706),[4]⟩,
  ⟨(1905,1929),[9]⟩,
  ⟨(1917,1929),[19]⟩,
  ⟨(1929,1953),[8, 20]⟩,
  ⟨(1941,1953),[10, 18]⟩,
  ⟨(1997,2057),[11]⟩,
  ⟨(2081,2141),[16]⟩,
  ⟨(2192,2200),[24]⟩,
  ⟨(2204,2248),[6]⟩,
  ⟨(2496,2504),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R978
