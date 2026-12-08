module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R882
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(241, 241), (309, 310), (309, 310), (309, 310), (309, 310), (309, 310), (309, 310), (317, 317), (309, 310), (309, 310), (309, 310), (309, 310)]
def word : Nat → Nat := fun i => (masks0_52[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1171),[3]⟩,
  ⟨(1176,1178),[15]⟩,
  ⟨(1236,1240),[6]⟩,
  ⟨(1244,1247),[23]⟩,
  ⟨(1477,1481),[1, 7]⟩,
  ⟨(1545,1550),[0, 5, 10, 11]⟩,
  ⟨(1553,1557),[17, 22]⟩,
  ⟨(1786,1791),[2, 8]⟩,
  ⟨(1862,1867),[19, 27]⟩,
  ⟨(2095,2101),[4, 14]⟩,
  ⟨(2103,2108),[16, 21, 25, 26]⟩,
  ⟨(2171,2177),[20, 28]⟩,
  ⟨(2404,2411),[13]⟩,
  ⟨(2412,2418),[24]⟩,
  ⟨(2472,2480),[9, 12]⟩,
  ⟨(2480,2487),[18]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R882
