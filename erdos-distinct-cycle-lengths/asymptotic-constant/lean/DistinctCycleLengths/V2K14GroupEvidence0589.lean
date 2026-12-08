module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R589
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 268), (269, 268), (291, 292), (291, 292), (267, 268), (291, 292), (339, 341), (267, 268), (339, 341), (341, 341), (267, 268), (267, 268), (339, 341), (146, 146), (292, 292)]
def word : Nat → Nat := fun i => (masks0_117[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(970,974),[4]⟩,
  ⟨(971,974),[26]⟩,
  ⟨(1116,1120),[7]⟩,
  ⟨(1117,1120),[0]⟩,
  ⟨(1118,1120),[14]⟩,
  ⟨(1503,1510),[3]⟩,
  ⟨(1507,1510),[35]⟩,
  ⟨(1627,1632),[1, 45]⟩,
  ⟨(1651,1656),[8]⟩,
  ⟨(1652,1656),[19]⟩,
  ⟨(1916,1924),[24]⟩,
  ⟨(1918,1924),[5, 12, 36, 42]⟩,
  ⟨(1919,1924),[6, 43]⟩,
  ⟨(1920,1924),[27]⟩,
  ⟨(2037,2046),[11]⟩,
  ⟨(2041,2046),[40]⟩,
  ⟨(2187,2192),[20]⟩,
  ⟨(2207,2216),[15, 21]⟩,
  ⟨(2208,2216),[22]⟩,
  ⟨(2209,2216),[9, 38]⟩,
  ⟨(2210,2216),[2, 10, 39, 46]⟩,
  ⟨(2211,2216),[29, 33]⟩,
  ⟨(2212,2216),[30]⟩,
  ⟨(2498,2508),[17]⟩,
  ⟨(2499,2508),[18, 25]⟩,
  ⟨(2501,2508),[13, 37]⟩,
  ⟨(2502,2508),[31]⟩,
  ⟨(2503,2508),[28, 32]⟩,
  ⟨(2573,2582),[23]⟩,
  ⟨(2576,2582),[41]⟩,
  ⟨(2790,2800),[16]⟩,
  ⟨(2794,2800),[34]⟩,
  ⟨(2962,2972),[44]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R589
