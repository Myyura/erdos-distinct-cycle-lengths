module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1145
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 307), (314, 307), (314, 307), (314, 307), (194, 201), (194, 196), (182, 208), (312, 307), (307, 324), (314, 307), (314, 307), (312, 307), (312, 307), (312, 307), (312, 307)]
def word : Nat → Nat := fun i => (masks0_157[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1248),[14]⟩,
  ⟨(1228,1256),[15, 28, 41]⟩,
  ⟨(1243,1245),[4, 9]⟩,
  ⟨(1623,1654),[1, 17]⟩,
  ⟨(1625,1640),[3, 32]⟩,
  ⟨(1628,1632),[2, 11, 44, 51]⟩,
  ⟨(1628,1637),[7, 22]⟩,
  ⟨(1635,1642),[0, 29]⟩,
  ⟨(2239,2264),[10, 37]⟩,
  ⟨(2239,2268),[19, 45]⟩,
  ⟨(2246,2256),[18, 25, 31, 38]⟩,
  ⟨(2247,2263),[5, 8, 46, 49]⟩,
  ⟨(2247,2268),[12, 26]⟩,
  ⟨(2251,2252),[6, 21]⟩,
  ⟨(2251,2256),[35, 48]⟩,
  ⟨(2251,2268),[30, 43]⟩,
  ⟨(2256,2259),[13, 40]⟩,
  ⟨(2256,2263),[16, 42]⟩,
  ⟨(2853,2892),[24, 50]⟩,
  ⟨(2865,2880),[34, 47]⟩,
  ⟨(2870,2887),[27, 53]⟩,
  ⟨(2875,2877),[20, 23, 33, 36]⟩,
  ⟨(2875,2882),[39, 52]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1145
