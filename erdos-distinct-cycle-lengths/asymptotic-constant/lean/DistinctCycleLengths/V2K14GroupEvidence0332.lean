module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R332
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(322, 322), (318, 318), (326, 326), (307, 308), (316, 318), (433, 434)]
def word : Nat → Nat := fun i => (masks0_5[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(951,952),[3]⟩,
  ⟨(964,966),[1]⟩,
  ⟨(1056,1060),[6]⟩,
  ⟨(1073,1074),[0]⟩,
  ⟨(1263,1266),[5]⟩,
  ⟨(1388,1390),[4]⟩,
  ⟨(1393,1396),[2]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R332
