module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1021
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 307), (314, 312), (314, 307), (314, 307), (182, 208), (194, 196), (194, 196), (312, 307), (312, 307), (314, 307), (314, 307), (312, 307), (312, 319), (312, 307), (312, 307)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1248),[9]⟩,
  ⟨(1228,1256),[15]⟩,
  ⟨(1233,1256),[28, 41]⟩,
  ⟨(1240,1248),[4, 14]⟩,
  ⟨(1620,1640),[44]⟩,
  ⟨(1625,1640),[2]⟩,
  ⟨(1628,1632),[0, 16, 30, 35]⟩,
  ⟨(1628,1637),[1, 7]⟩,
  ⟨(1628,1644),[3, 19]⟩,
  ⟨(1632,1640),[51]⟩,
  ⟨(1637,1640),[11]⟩,
  ⟨(2234,2264),[49]⟩,
  ⟨(2234,2268),[31]⟩,
  ⟨(2239,2264),[8]⟩,
  ⟨(2239,2268),[18]⟩,
  ⟨(2246,2252),[10, 24]⟩,
  ⟨(2246,2256),[43, 48]⟩,
  ⟨(2246,2264),[46]⟩,
  ⟨(2246,2268),[38]⟩,
  ⟨(2251,2256),[17, 22, 29, 42]⟩,
  ⟨(2251,2264),[5]⟩,
  ⟨(2251,2268),[25]⟩,
  ⟨(2252,2258),[13, 27, 34, 39]⟩,
  ⟨(2252,2263),[6, 12]⟩,
  ⟨(2256,2263),[32, 45]⟩,
  ⟨(2848,2892),[36]⟩,
  ⟨(2853,2892),[23]⟩,
  ⟨(2860,2892),[33]⟩,
  ⟨(2865,2880),[37, 50]⟩,
  ⟨(2865,2892),[20]⟩,
  ⟨(2872,2880),[47, 52]⟩,
  ⟨(2877,2880),[21, 26, 40, 53]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 54 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 54 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1021
