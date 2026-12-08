module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R197
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 142), (339, 340), (339, 340), (339, 340), (339, 340), (268, 269), (268, 269), (268, 269), (268, 269), (284, 284), (284, 284), (268, 269), (268, 269), (284, 284), (284, 284)]
def word : Nat → Nat := fun i => (masks0_137[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(962,964),[0, 26]⟩,
  ⟨(1104,1106),[2, 25, 38]⟩,
  ⟨(1498,1502),[1, 14]⟩,
  ⟨(1624,1629),[3, 7]⟩,
  ⟨(1640,1644),[24, 37]⟩,
  ⟨(1908,1913),[4, 5, 8, 9, 15, 19, 27, 31]⟩,
  ⟨(2034,2040),[13, 23]⟩,
  ⟨(2176,2182),[36]⟩,
  ⟨(2192,2197),[6, 10, 16, 17, 20, 21, 28, 29, 32, 33, 39, 43]⟩,
  ⟨(2476,2481),[18, 22, 30, 34, 40, 41, 44, 45]⟩,
  ⟨(2570,2578),[12, 35]⟩,
  ⟨(2760,2765),[42, 46]⟩,
  ⟨(2964,2974),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R197
