module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R519
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(286, 288), (281, 282), (281, 282), (281, 282), (326, 323), (281, 282), (281, 282), (281, 282), (281, 282), (286, 288), (286, 288), (281, 282), (281, 282), (286, 288), (286, 288)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1134,1140),[2, 27, 28, 42]⟩,
  ⟨(1179,1181),[0]⟩,
  ⟨(1405,1410),[7]⟩,
  ⟨(1450,1451),[3]⟩,
  ⟨(1696,1704),[14, 26, 41]⟩,
  ⟨(1741,1745),[1, 29]⟩,
  ⟨(1977,1986),[4, 5, 10, 18, 19, 21, 32, 33, 35, 47]⟩,
  ⟨(2022,2027),[6, 8, 9, 17, 22, 23, 31, 36, 37, 43]⟩,
  ⟨(2258,2268),[12, 40]⟩,
  ⟨(2303,2309),[15, 25, 30]⟩,
  ⟨(2549,2562),[24, 38, 44, 45, 50]⟩,
  ⟨(2594,2603),[20, 34, 46, 48, 49]⟩,
  ⟨(2820,2832),[11]⟩,
  ⟨(2865,2873),[13, 16, 39, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R519
