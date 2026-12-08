module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1229
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(379, 386), (360, 362), (360, 362), (288, 290), (288, 290), (288, 290), (288, 290), (298, 280), (288, 290), (264, 266), (288, 290), (288, 290), (288, 290), (274, 256), (288, 290)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1406,1436),[6]⟩,
  ⟨(1416,1426),[13, 18, 40, 44, 50]⟩,
  ⟨(1579,1594),[29]⟩,
  ⟨(1584,1589),[1]⟩,
  ⟨(1584,1594),[0, 7]⟩,
  ⟨(1603,1618),[3]⟩,
  ⟨(1608,1613),[15]⟩,
  ⟨(1682,1690),[31, 56]⟩,
  ⟨(1730,1738),[8, 19]⟩,
  ⟨(1850,1858),[5, 43]⟩,
  ⟨(1864,1887),[2]⟩,
  ⟨(1867,1884),[36]⟩,
  ⟨(1891,1908),[11, 16]⟩,
  ⟨(2252,2276),[39, 48]⟩,
  ⟨(2304,2320),[27]⟩,
  ⟨(2420,2444),[14, 17]⟩,
  ⟨(2424,2440),[33, 51]⟩,
  ⟨(2429,2430),[41, 46]⟩,
  ⟨(2453,2454),[9, 22, 30, 53]⟩,
  ⟨(2477,2478),[4, 23]⟩,
  ⟨(2566,2588),[25]⟩,
  ⟨(2576,2578),[34]⟩,
  ⟨(2686,2708),[32, 55]⟩,
  ⟨(2696,2698),[38, 49]⟩,
  ⟨(2710,2727),[42, 45]⟩,
  ⟨(2717,2720),[35, 52]⟩,
  ⟨(2731,2754),[54]⟩,
  ⟨(2734,2751),[10, 21]⟩,
  ⟨(2736,2754),[20]⟩,
  ⟨(2741,2744),[28, 37, 47]⟩,
  ⟨(2744,2746),[26]⟩,
  ⟨(2755,2778),[24]⟩,
  ⟨(2765,2768),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1229
