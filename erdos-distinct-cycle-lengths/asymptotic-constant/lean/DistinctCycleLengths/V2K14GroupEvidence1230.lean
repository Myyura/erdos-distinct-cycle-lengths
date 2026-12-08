module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1230
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(192, 193), (180, 181), (180, 181), (144, 145), (144, 145), (144, 145), (144, 145), (144, 145), (144, 145), (132, 133), (144, 145), (144, 145), (144, 145), (132, 133), (144, 145)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1416,1426),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1584,1594),[0, 1, 7, 29]⟩,
  ⟨(1608,1618),[3, 15]⟩,
  ⟨(1680,1692),[31, 56]⟩,
  ⟨(1728,1740),[8, 19]⟩,
  ⟨(1848,1860),[5, 43]⟩,
  ⟨(1872,1884),[2, 36]⟩,
  ⟨(1896,1908),[11, 16]⟩,
  ⟨(2256,2272),[39, 48]⟩,
  ⟨(2304,2320),[27]⟩,
  ⟨(2424,2440),[14, 17, 33, 41, 46, 51]⟩,
  ⟨(2448,2464),[9, 22, 30, 53]⟩,
  ⟨(2472,2488),[4, 23]⟩,
  ⟨(2568,2586),[25, 34]⟩,
  ⟨(2688,2706),[32, 38, 49, 55]⟩,
  ⟨(2712,2730),[35, 42, 45, 52]⟩,
  ⟨(2736,2754),[10, 20, 21, 26, 28, 37, 47, 54]⟩,
  ⟨(2760,2778),[12, 24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1230
