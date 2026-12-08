module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R992
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(230, 224), (347, 361), (362, 364), (364, 374), (362, 364), (230, 226), (362, 364), (362, 364), (235, 224)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1071,1089),[3]⟩,
  ⟨(1088,1102),[1]⟩,
  ⟨(1171,1185),[6]⟩,
  ⟨(1176,1189),[0]⟩,
  ⟨(1178,1189),[13]⟩,
  ⟨(1531,1539),[8]⟩,
  ⟨(1536,1537),[4]⟩,
  ⟨(1536,1539),[9]⟩,
  ⟨(1548,1552),[10]⟩,
  ⟨(1550,1553),[2]⟩,
  ⟨(1552,1553),[11]⟩,
  ⟨(1900,1911),[5]⟩,
  ⟨(1900,1913),[7]⟩,
  ⟨(1906,1908),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R992
