module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R957
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 271), (291, 295), (273, 280), (324, 315), (291, 295), (291, 283), (299, 303), (267, 271), (267, 271), (267, 271), (291, 295), (291, 295), (291, 291), (267, 271), (267, 271)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1120),[16]⟩,
  ⟨(1116,1132),[1, 48]⟩,
  ⟨(1148,1160),[11]⟩,
  ⟨(1155,1157),[3]⟩,
  ⟨(1416,1423),[26]⟩,
  ⟨(1421,1432),[0]⟩,
  ⟨(1650,1662),[36]⟩,
  ⟨(1682,1702),[45]⟩,
  ⟨(1698,1710),[14]⟩,
  ⟨(1721,1735),[7]⟩,
  ⟨(1737,1747),[5]⟩,
  ⟨(1923,1950),[29, 31]⟩,
  ⟨(1950,1965),[27]⟩,
  ⟨(1955,1974),[2]⟩,
  ⟨(1955,1986),[15, 17, 33, 35]⟩,
  ⟨(1971,1986),[12, 44]⟩,
  ⟨(1998,2001),[8, 10, 40, 42]⟩,
  ⟨(1998,2013),[22]⟩,
  ⟨(2003,2022),[47]⟩,
  ⟨(2029,2030),[4, 6]⟩,
  ⟨(2030,2041),[19, 37]⟩,
  ⟨(2216,2232),[32]⟩,
  ⟨(2232,2252),[34]⟩,
  ⟨(2255,2277),[41]⟩,
  ⟨(2303,2325),[9]⟩,
  ⟨(2319,2325),[18]⟩,
  ⟨(2505,2528),[13, 46]⟩,
  ⟨(2505,2540),[24, 25]⟩,
  ⟨(2532,2555),[23]⟩,
  ⟨(2537,2564),[49]⟩,
  ⟨(2564,2583),[20, 39]⟩,
  ⟨(2612,2619),[50, 51]⟩,
  ⟨(2789,2807),[28]⟩,
  ⟨(2798,2822),[30]⟩,
  ⟨(2837,2867),[43]⟩,
  ⟨(2853,2867),[38]⟩,
  ⟨(2885,2903),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R957
