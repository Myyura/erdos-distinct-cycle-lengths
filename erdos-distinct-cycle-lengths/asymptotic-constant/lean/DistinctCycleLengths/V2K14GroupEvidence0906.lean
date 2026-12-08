module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R906
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 278), (285, 288), (279, 281), (301, 298), (279, 281), (279, 281), (279, 281), (279, 281), (279, 281), (281, 278), (281, 278), (279, 281), (279, 281), (281, 278), (281, 278)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1120),[0, 2, 27, 42]⟩,
  ⟨(1142,1148),[28]⟩,
  ⟨(1401,1412),[7]⟩,
  ⟨(1417,1422),[3]⟩,
  ⟨(1678,1680),[1, 26, 41]⟩,
  ⟨(1704,1706),[14, 29]⟩,
  ⟨(1963,1968),[8, 9, 10, 17, 18, 19, 31, 32, 33, 47]⟩,
  ⟨(1978,1979),[4, 5, 6, 21, 22, 23, 35, 36, 37, 43]⟩,
  ⟨(2236,2242),[25, 40]⟩,
  ⟨(2264,2266),[12, 15, 30]⟩,
  ⟨(2524,2525),[20, 34, 48, 49, 50]⟩,
  ⟨(2534,2541),[24, 38, 44, 45, 46]⟩,
  ⟨(2794,2804),[39]⟩,
  ⟨(2822,2828),[11, 13, 16, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R906
