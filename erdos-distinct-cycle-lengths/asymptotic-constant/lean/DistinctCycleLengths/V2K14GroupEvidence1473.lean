module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1473
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(216, 212), (363, 362), (362, 362), (359, 362), (362, 365), (214, 211), (364, 364), (368, 369), (212, 211)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1088,1089),[3]⟩,
  ⟨(1089,1096),[1]⟩,
  ⟨(1147,1152),[6]⟩,
  ⟨(1150,1152),[0]⟩,
  ⟨(1155,1158),[13]⟩,
  ⟨(1511,1513),[11]⟩,
  ⟨(1511,1515),[10]⟩,
  ⟨(1514,1517),[4]⟩,
  ⟨(1515,1519),[9]⟩,
  ⟨(1516,1517),[2]⟩,
  ⟨(1519,1523),[8]⟩,
  ⟨(1872,1873),[7]⟩,
  ⟨(1880,1882),[5]⟩,
  ⟨(1883,1886),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1473
