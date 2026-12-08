module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R99
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(339, 341), (270, 268), (291, 292), (147, 146), (291, 292), (267, 268), (339, 341), (339, 341), (269, 268), (267, 268), (339, 341), (267, 268), (291, 292), (293, 292), (267, 268)]
def word : Nat → Nat := fun i => (masks0_160[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(969,974),[14]⟩,
  ⟨(971,974),[1]⟩,
  ⟨(1118,1120),[3, 13]⟩,
  ⟨(1119,1120),[23]⟩,
  ⟨(1503,1510),[11]⟩,
  ⟨(1506,1510),[35]⟩,
  ⟨(1628,1632),[36]⟩,
  ⟨(1629,1632),[6]⟩,
  ⟨(1654,1656),[9]⟩,
  ⟨(1655,1656),[26]⟩,
  ⟨(1917,1924),[41]⟩,
  ⟨(1919,1924),[24, 45]⟩,
  ⟨(1920,1924),[4, 19]⟩,
  ⟨(1921,1924),[37]⟩,
  ⟨(1922,1924),[0, 8]⟩,
  ⟨(2039,2046),[7]⟩,
  ⟨(2042,2046),[38]⟩,
  ⟨(2191,2192),[32]⟩,
  ⟨(2208,2216),[29, 39]⟩,
  ⟨(2210,2216),[33, 43]⟩,
  ⟨(2211,2216),[17]⟩,
  ⟨(2212,2216),[25, 46]⟩,
  ⟨(2213,2216),[5, 10, 15, 20]⟩,
  ⟨(2215,2216),[2]⟩,
  ⟨(2499,2508),[27]⟩,
  ⟨(2501,2508),[31, 40]⟩,
  ⟨(2503,2508),[34]⟩,
  ⟨(2504,2508),[18, 21]⟩,
  ⟨(2506,2508),[12, 16]⟩,
  ⟨(2576,2582),[30]⟩,
  ⟨(2578,2582),[44]⟩,
  ⟨(2792,2800),[28]⟩,
  ⟨(2797,2800),[22]⟩,
  ⟨(2963,2972),[42]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R99
