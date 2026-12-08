module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3042
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 144), (363, 320), (363, 320), (2, 66), (268, 272), (268, 272), (325, 389), (316, 380), (284, 288), (268, 272), (268, 272), (296, 288), (284, 288)]
def word : Nat → Nat := fun i => (masks0_113[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(925,1057),[14]⟩,
  ⟨(928,1010),[0]⟩,
  ⟨(1116,1120),[2, 25]⟩,
  ⟨(1359,1454),[3]⟩,
  ⟨(1368,1463),[7]⟩,
  ⟨(1472,1558),[1]⟩,
  ⟨(1473,1601),[13]⟩,
  ⟨(1640,1664),[24]⟩,
  ⟨(1643,1742),[4, 19]⟩,
  ⟨(1652,1751),[8, 15]⟩,
  ⟨(1655,1742),[5]⟩,
  ⟨(1664,1751),[9]⟩,
  ⟨(1927,2030),[20]⟩,
  ⟨(1936,2039),[16]⟩,
  ⟨(1939,2030),[6, 21]⟩,
  ⟨(1948,2039),[10, 17]⟩,
  ⟨(1997,2145),[12]⟩,
  ⟨(2016,2082),[23]⟩,
  ⟨(2223,2318),[22]⟩,
  ⟨(2232,2327),[18]⟩,
  ⟨(2439,2497),[11]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3042
