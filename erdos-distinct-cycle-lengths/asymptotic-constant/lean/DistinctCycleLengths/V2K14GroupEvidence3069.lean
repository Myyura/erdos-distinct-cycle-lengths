module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3069
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(137, 135), (347, 343), (347, 343), (179, 191), (278, 275), (278, 275), (275, 271), (287, 283), (332, 344), (332, 344)]
def word : Nat → Nat := fun i => (masks0_30[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(951,971),[6]⟩,
  ⟨(957,969),[7]⟩,
  ⟨(1104,1118),[11]⟩,
  ⟨(1273,1288),[0, 1]⟩,
  ⟨(1495,1509),[10]⟩,
  ⟨(1519,1537),[3]⟩,
  ⟨(1548,1559),[8, 9]⟩,
  ⟨(1560,1571),[4, 5]⟩,
  ⟨(1835,1842),[12, 13]⟩,
  ⟨(1914,1924),[2]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fff := by decide +kernel
theorem ends0 : part0.all (groupCheck 14 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 14 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3069
