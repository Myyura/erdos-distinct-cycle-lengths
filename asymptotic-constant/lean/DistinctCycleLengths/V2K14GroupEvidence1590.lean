module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1590
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(220, 218), (369, 367), (363, 367), (365, 364), (364, 365), (222, 217), (365, 368), (364, 369), (220, 215)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1093,1098),[1]⟩,
  ⟨(1097,1102),[3]⟩,
  ⟨(1165,1167),[0]⟩,
  ⟨(1166,1176),[6]⟩,
  ⟨(1169,1171),[13]⟩,
  ⟨(1529,1536),[11]⟩,
  ⟨(1532,1533),[2]⟩,
  ⟨(1533,1538),[4]⟩,
  ⟨(1534,1535),[10]⟩,
  ⟨(1535,1538),[9]⟩,
  ⟨(1536,1539),[8]⟩,
  ⟨(1895,1903),[7]⟩,
  ⟨(1898,1904),[12]⟩,
  ⟨(1901,1903),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1590
