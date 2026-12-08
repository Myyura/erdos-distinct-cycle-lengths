module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R954
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 282), (277, 278), (277, 278), (277, 278), (277, 278), (282, 282), (277, 278), (282, 282), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (282, 282), (282, 282)]
def word : Nat → Nat := fun i => (masks0_142[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1113,1116),[7, 46]⟩,
  ⟨(1118,1120),[0, 2, 35]⟩,
  ⟨(1390,1394),[3, 14]⟩,
  ⟨(1667,1672),[8, 45]⟩,
  ⟨(1672,1676),[1]⟩,
  ⟨(1677,1680),[27, 28]⟩,
  ⟨(1944,1950),[36, 47]⟩,
  ⟨(1949,1954),[10, 11, 12, 21, 22, 23, 31, 32, 33, 40, 41, 42]⟩,
  ⟨(1954,1958),[4, 5, 6, 15, 16, 17]⟩,
  ⟨(2221,2228),[9, 44]⟩,
  ⟨(2231,2236),[26, 29]⟩,
  ⟨(2236,2240),[19]⟩,
  ⟨(2508,2514),[37, 38, 39, 48, 49, 50]⟩,
  ⟨(2513,2518),[13, 24, 34, 43]⟩,
  ⟨(2770,2780),[51]⟩,
  ⟨(2785,2792),[25, 30]⟩,
  ⟨(2790,2796),[18, 20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R954
