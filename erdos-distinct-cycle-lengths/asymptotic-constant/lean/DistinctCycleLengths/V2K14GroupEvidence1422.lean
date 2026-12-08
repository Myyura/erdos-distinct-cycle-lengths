module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1422
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(211, 230), (368, 375), (368, 363), (368, 363), (368, 363), (368, 375), (223, 196), (368, 363), (223, 196)]
def word : Nat → Nat := fun i => (masks0_23[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1101,1104),[1, 7]⟩,
  ⟨(1130,1182),[13]⟩,
  ⟨(1152,1170),[0]⟩,
  ⟨(1164,1170),[3]⟩,
  ⟨(1481,1550),[6]⟩,
  ⟨(1505,1550),[11]⟩,
  ⟨(1515,1538),[5]⟩,
  ⟨(1527,1538),[2, 8]⟩,
  ⟨(1538,1539),[10]⟩,
  ⟨(1856,1918),[4]⟩,
  ⟨(1890,1906),[12]⟩,
  ⟨(1902,1906),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1422
