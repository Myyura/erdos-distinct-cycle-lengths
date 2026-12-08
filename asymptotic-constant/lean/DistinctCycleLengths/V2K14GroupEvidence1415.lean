module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1415
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(394, 406), (344, 358), (217, 190), (260, 262), (231, 199), (385, 387), (376, 381), (316, 316), (280, 292)]
def word : Nat → Nat := fun i => (masks0_26[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1041,1060),[12]⟩,
  ⟨(1054,1080),[1]⟩,
  ⟨(1128,1168),[3]⟩,
  ⟨(1150,1151),[0]⟩,
  ⟨(1164,1192),[9]⟩,
  ⟨(1417,1418),[2]⟩,
  ⟨(1426,1457),[8]⟩,
  ⟨(1450,1463),[6]⟩,
  ⟨(1492,1534),[5]⟩,
  ⟨(1612,1614),[7]⟩,
  ⟨(1626,1632),[11]⟩,
  ⟨(1790,1823),[10]⟩,
  ⟨(1885,1898),[4]⟩,
  ⟨(1894,1898),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1415
