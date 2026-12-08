module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1225
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(194, 192), (364, 368), (366, 370), (364, 368), (364, 368), (218, 216), (345, 340), (369, 364), (220, 218)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1075,1078),[3]⟩,
  ⟨(1097,1100),[1]⟩,
  ⟨(1138,1152),[13]⟩,
  ⟨(1140,1144),[6]⟩,
  ⟨(1144,1148),[0]⟩,
  ⟨(1486,1487),[4, 10]⟩,
  ⟨(1508,1509),[8]⟩,
  ⟨(1510,1511),[11]⟩,
  ⟨(1512,1513),[2]⟩,
  ⟨(1536,1537),[9]⟩,
  ⟨(1850,1856),[5, 12]⟩,
  ⟨(1896,1908),[7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1225
