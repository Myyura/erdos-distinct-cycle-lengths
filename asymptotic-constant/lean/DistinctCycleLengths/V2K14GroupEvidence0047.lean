module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R47
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(148, 150), (141, 142), (141, 142), (141, 142), (145, 142), (141, 142), (141, 142), (141, 142), (141, 142), (148, 150), (148, 150), (141, 142), (141, 142), (148, 150), (148, 150)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1156,1168),[2, 27, 28, 42]⟩,
  ⟨(1164,1168),[0]⟩,
  ⟨(1410,1420),[7]⟩,
  ⟨(1418,1420),[3]⟩,
  ⟨(1720,1736),[14, 26, 41]⟩,
  ⟨(1728,1736),[1, 29]⟩,
  ⟨(2002,2020),[4, 5, 10, 18, 19, 21, 32, 33, 35, 47]⟩,
  ⟨(2010,2020),[6, 8, 9, 17, 22, 23, 31, 36, 37, 43]⟩,
  ⟨(2284,2304),[12, 40]⟩,
  ⟨(2292,2304),[15, 25, 30]⟩,
  ⟨(2594,2620),[24, 38, 44, 45, 50]⟩,
  ⟨(2602,2620),[20, 34, 46, 48, 49]⟩,
  ⟨(2848,2872),[11]⟩,
  ⟨(2856,2872),[13, 16, 39, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R47
