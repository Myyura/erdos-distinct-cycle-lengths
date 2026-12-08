module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1197
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 307), (290, 312), (314, 307), (314, 307), (182, 208), (218, 196), (194, 196), (312, 295), (312, 307), (314, 307), (314, 307), (312, 307), (312, 319), (312, 319), (312, 307)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1248),[4, 9]⟩,
  ⟨(1228,1256),[15]⟩,
  ⟨(1232,1233),[28, 41]⟩,
  ⟨(1248,1252),[14]⟩,
  ⟨(1620,1652),[35]⟩,
  ⟨(1625,1628),[7]⟩,
  ⟨(1628,1632),[0, 3, 16, 19]⟩,
  ⟨(1628,1649),[1]⟩,
  ⟨(1632,1664),[44, 51]⟩,
  ⟨(1637,1640),[2, 11]⟩,
  ⟨(1644,1652),[30]⟩,
  ⟨(2222,2288),[49]⟩,
  ⟨(2227,2264),[8]⟩,
  ⟨(2232,2251),[29, 32, 42, 45]⟩,
  ⟨(2234,2280),[48]⟩,
  ⟨(2239,2256),[22]⟩,
  ⟨(2246,2252),[10, 24]⟩,
  ⟨(2246,2288),[46]⟩,
  ⟨(2246,2292),[31, 38]⟩,
  ⟨(2251,2264),[5]⟩,
  ⟨(2251,2268),[18, 25]⟩,
  ⟨(2252,2263),[6, 12]⟩,
  ⟨(2252,2270),[13, 27]⟩,
  ⟨(2256,2263),[17]⟩,
  ⟨(2258,2276),[34, 39]⟩,
  ⟨(2258,2280),[43]⟩,
  ⟨(2836,2916),[36]⟩,
  ⟨(2841,2892),[23]⟩,
  ⟨(2856,2865),[37, 50]⟩,
  ⟨(2856,2889),[40, 53]⟩,
  ⟨(2860,2916),[33]⟩,
  ⟨(2865,2892),[20]⟩,
  ⟨(2872,2904),[47, 52]⟩,
  ⟨(2877,2880),[21, 26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1197
