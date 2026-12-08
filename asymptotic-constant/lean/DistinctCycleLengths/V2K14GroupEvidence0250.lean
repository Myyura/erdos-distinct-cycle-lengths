module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R250
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 341), (147, 146), (339, 341), (267, 268), (339, 341), (339, 341), (269, 268), (267, 268), (267, 268), (291, 292), (267, 268), (291, 292), (291, 292), (293, 292), (267, 268)]
def word : Nat → Nat := fun i => (masks0_158[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(969,974),[7]⟩,
  ⟨(972,974),[26]⟩,
  ⟨(1118,1120),[6, 21, 30]⟩,
  ⟨(1505,1510),[14]⟩,
  ⟨(1508,1510),[3]⟩,
  ⟨(1628,1632),[0]⟩,
  ⟨(1629,1632),[12]⟩,
  ⟨(1650,1656),[24]⟩,
  ⟨(1654,1656),[29]⟩,
  ⟨(1917,1924),[37]⟩,
  ⟨(1919,1924),[8, 16]⟩,
  ⟨(1920,1924),[4, 19]⟩,
  ⟨(1921,1924),[15]⟩,
  ⟨(1922,1924),[1, 27]⟩,
  ⟨(2037,2046),[17]⟩,
  ⟨(2044,2046),[2]⟩,
  ⟨(2186,2192),[43]⟩,
  ⟨(2208,2216),[31, 42]⟩,
  ⟨(2210,2216),[23, 28]⟩,
  ⟨(2211,2216),[10]⟩,
  ⟨(2212,2216),[5, 22]⟩,
  ⟨(2213,2216),[9, 18, 33, 40]⟩,
  ⟨(2215,2216),[39]⟩,
  ⟨(2499,2508),[35]⟩,
  ⟨(2501,2508),[34, 41]⟩,
  ⟨(2503,2508),[11]⟩,
  ⟨(2504,2508),[25, 45]⟩,
  ⟨(2506,2508),[32, 44]⟩,
  ⟨(2573,2582),[38]⟩,
  ⟨(2576,2582),[20]⟩,
  ⟨(2792,2800),[46]⟩,
  ⟨(2797,2800),[36]⟩,
  ⟨(2963,2972),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R250
