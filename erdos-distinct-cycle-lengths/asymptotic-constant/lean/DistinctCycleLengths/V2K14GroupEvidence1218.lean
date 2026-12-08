module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1218
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 144), (363, 320), (363, 320), (327, 332), (327, 332), (268, 272), (268, 272), (268, 272), (268, 272), (284, 288), (284, 288), (268, 272), (268, 272), (296, 288), (284, 288)]
def word : Nat → Nat := fun i => (masks0_137[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(928,1010),[0]⟩,
  ⟨(938,952),[26]⟩,
  ⟨(1104,1120),[38]⟩,
  ⟨(1116,1120),[2, 25]⟩,
  ⟨(1472,1558),[1]⟩,
  ⟨(1474,1496),[14]⟩,
  ⟨(1612,1636),[3, 7]⟩,
  ⟨(1640,1664),[24]⟩,
  ⟨(1652,1664),[37]⟩,
  ⟨(1900,1920),[4, 8, 15, 19, 27, 31]⟩,
  ⟨(1900,1932),[5, 9]⟩,
  ⟨(2016,2082),[23]⟩,
  ⟨(2022,2040),[13]⟩,
  ⟨(2176,2208),[36]⟩,
  ⟨(2188,2204),[16, 20, 28, 32, 39, 43]⟩,
  ⟨(2188,2216),[6, 10, 17, 21, 29, 33]⟩,
  ⟨(2476,2488),[40, 44]⟩,
  ⟨(2476,2500),[18, 22, 30, 34, 41, 45]⟩,
  ⟨(2546,2584),[12]⟩,
  ⟨(2560,2618),[35]⟩,
  ⟨(2764,2784),[42, 46]⟩,
  ⟨(2936,2988),[11]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1218
