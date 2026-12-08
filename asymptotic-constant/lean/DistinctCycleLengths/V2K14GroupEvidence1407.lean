module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1407
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 292), (282, 286), (282, 286), (282, 286), (282, 286), (282, 286), (282, 286), (282, 286), (282, 286), (297, 291), (299, 292), (282, 286), (282, 286), (299, 292), (299, 292)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1155,1160),[28, 42]⟩,
  ⟨(1156,1162),[0, 2, 27]⟩,
  ⟨(1410,1430),[3, 7]⟩,
  ⟨(1724,1727),[29, 41]⟩,
  ⟨(1726,1728),[1, 14, 26]⟩,
  ⟨(2006,2013),[31, 32, 33, 35, 36, 37, 43, 47]⟩,
  ⟨(2008,2014),[4, 5, 6, 8, 9, 10, 17, 18, 19, 21, 22, 23]⟩,
  ⟨(2288,2299),[30, 40]⟩,
  ⟨(2290,2300),[12, 15, 25]⟩,
  ⟨(2597,2604),[34, 38, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2598,2606),[20, 24]⟩,
  ⟨(2852,2871),[39, 51]⟩,
  ⟨(2854,2872),[11, 13, 16]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1407
