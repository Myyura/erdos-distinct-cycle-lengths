module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1221
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(209, 212), (357, 359), (362, 364), (357, 364), (362, 364), (224, 226), (379, 376), (379, 371), (230, 224)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1098,1099),[1, 3]⟩,
  ⟨(1147,1161),[6]⟩,
  ⟨(1163,1164),[0]⟩,
  ⟨(1197,1212),[13]⟩,
  ⟨(1531,1532),[8]⟩,
  ⟨(1531,1542),[10]⟩,
  ⟨(1535,1537),[2, 4]⟩,
  ⟨(1544,1552),[9]⟩,
  ⟨(1552,1554),[11]⟩,
  ⟨(1892,1901),[7]⟩,
  ⟨(1906,1911),[5]⟩,
  ⟨(1913,1915),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1221
