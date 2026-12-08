module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R360
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(288, 280), (282, 288), (282, 288), (282, 288), (282, 288), (282, 288), (282, 288), (282, 288), (282, 288), (287, 280), (288, 280), (282, 288), (282, 288), (288, 280), (288, 280)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1139),[28, 42]⟩,
  ⟨(1136,1140),[0, 2, 27]⟩,
  ⟨(1410,1440),[3, 7]⟩,
  ⟨(1703,1712),[29, 41]⟩,
  ⟨(1704,1712),[1, 14, 26]⟩,
  ⟨(1985,2000),[31, 32, 33, 35, 36, 37, 43, 47]⟩,
  ⟨(1986,2000),[4, 5, 6, 8, 9, 10, 17, 18, 19, 21, 22, 23]⟩,
  ⟨(2267,2288),[30, 40]⟩,
  ⟨(2268,2288),[12, 15, 25]⟩,
  ⟨(2560,2561),[34, 38, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2560,2562),[20, 24]⟩,
  ⟨(2831,2864),[39, 51]⟩,
  ⟨(2832,2864),[11, 13, 16]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R360
