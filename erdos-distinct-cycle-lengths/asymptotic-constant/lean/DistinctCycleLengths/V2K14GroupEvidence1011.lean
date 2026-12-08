module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1011
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(219, 218), (385, 387), (373, 375), (349, 351), (361, 363), (207, 206), (337, 339), (385, 387), (219, 218)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1095,1101),[1, 3]⟩,
  ⟨(1148,1150),[13]⟩,
  ⟨(1160,1162),[6]⟩,
  ⟨(1172,1174),[0]⟩,
  ⟨(1473,1477),[11]⟩,
  ⟨(1485,1489),[10]⟩,
  ⟨(1521,1525),[4]⟩,
  ⟨(1545,1549),[2]⟩,
  ⟨(1557,1561),[8]⟩,
  ⟨(1569,1573),[9]⟩,
  ⟨(1882,1888),[12]⟩,
  ⟨(1894,1900),[5, 7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1011
