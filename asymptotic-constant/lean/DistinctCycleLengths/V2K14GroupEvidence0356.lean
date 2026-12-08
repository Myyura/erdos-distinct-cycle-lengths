module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R356
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 278), (303, 309), (294, 298), (306, 301), (294, 298), (294, 298), (294, 298), (294, 298), (294, 298), (284, 278), (284, 278), (294, 298), (294, 298), (284, 278), (284, 278)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1152,1156),[0, 2, 27, 42]⟩,
  ⟨(1166,1177),[28]⟩,
  ⟨(1479,1501),[7]⟩,
  ⟨(1482,1493),[3]⟩,
  ⟨(1744,1748),[1, 26, 41]⟩,
  ⟨(1762,1765),[14, 29]⟩,
  ⟨(2047,2057),[8, 9, 10, 17, 18, 19, 31, 32, 33, 47]⟩,
  ⟨(2049,2050),[4, 5, 6, 21, 22, 23, 35, 36, 37, 43]⟩,
  ⟨(2332,2344),[25, 40]⟩,
  ⟨(2353,2358),[12, 15, 30]⟩,
  ⟨(2605,2618),[24, 38, 44, 45, 46]⟩,
  ⟨(2613,2615),[20, 34, 48, 49, 50]⟩,
  ⟨(2920,2940),[39]⟩,
  ⟨(2941,2954),[11, 13, 16, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R356
