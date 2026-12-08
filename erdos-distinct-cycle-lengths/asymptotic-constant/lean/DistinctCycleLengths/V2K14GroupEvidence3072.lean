module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3072
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(323, 322), (323, 322), (323, 322), (323, 322), (177, 178), (177, 178), (177, 178), (134, 146), (323, 322), (323, 322), (134, 146), (134, 146)]
def word : Nat → Nat := fun i => (masks0_74[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1268,1292),[0, 1, 2, 4, 9, 14]⟩,
  ⟨(1288,1292),[3, 7, 11]⟩,
  ⟨(1914,1936),[5, 6, 8, 10, 12, 13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fff := by decide +kernel
theorem ends0 : part0.all (groupCheck 15 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 15 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3072
