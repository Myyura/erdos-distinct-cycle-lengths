module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1144
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(351, 387), (390, 361), (229, 228), (219, 230), (219, 206), (373, 375), (337, 363), (354, 346), (378, 363)]
def word : Nat → Nat := fun i => (masks0_26[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1088,1101),[12]⟩,
  ⟨(1094,1095),[1]⟩,
  ⟨(1157,1165),[9]⟩,
  ⟨(1158,1175),[3]⟩,
  ⟨(1177,1208),[0]⟩,
  ⟨(1490,1530),[5]⟩,
  ⟨(1507,1508),[6]⟩,
  ⟨(1509,1583),[11]⟩,
  ⟨(1528,1570),[2]⟩,
  ⟨(1533,1589),[8]⟩,
  ⟨(1552,1559),[7]⟩,
  ⟨(1894,1910),[4]⟩,
  ⟨(1902,1903),[13]⟩,
  ⟨(1904,1905),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1144
