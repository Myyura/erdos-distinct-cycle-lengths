module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R880
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(353, 354), (290, 291), (278, 277), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (272, 270), (382, 384), (290, 291), (290, 291)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1160,1164),[1, 15]⟩,
  ⟨(1192,1193),[6]⟩,
  ⟨(1223,1227),[14]⟩,
  ⟨(1234,1236),[13]⟩,
  ⟨(1240,1243),[3]⟩,
  ⟨(1710,1711),[9, 22, 23]⟩,
  ⟨(1740,1746),[17]⟩,
  ⟨(1773,1774),[8]⟩,
  ⟨(1803,1809),[0, 2, 16]⟩,
  ⟨(1814,1818),[11, 25, 27]⟩,
  ⟨(1820,1825),[19]⟩,
  ⟨(1877,1881),[10]⟩,
  ⟨(1883,1888),[4, 5, 18]⟩,
  ⟨(2290,2293),[7]⟩,
  ⟨(2353,2356),[24]⟩,
  ⟨(2400,2407),[21]⟩,
  ⟨(2457,2463),[12, 26]⟩,
  ⟨(2463,2470),[20]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R880
