module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R768
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(316, 316), (312, 312), (316, 317), (305, 306), (320, 320), (427, 428)]
def word : Nat → Nat := fun i => (masks0_2[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(937,939),[3]⟩,
  ⟨(948,949),[1]⟩,
  ⟨(1052,1054),[6]⟩,
  ⟨(1055,1056),[0]⟩,
  ⟨(1253,1254),[5]⟩,
  ⟨(1360,1363),[4]⟩,
  ⟨(1379,1381),[2]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f := by decide +kernel
theorem ends0 : part0.all (groupCheck 7 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7f
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 7 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R768
