module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1012
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(243, 244), (243, 268), (243, 244), (303, 304), (315, 316), (320, 287), (291, 316), (315, 304), (315, 316), (298, 345), (315, 316), (315, 316), (315, 321), (344, 287), (320, 321)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1407,1448),[29]⟩,
  ⟨(1412,1419),[15]⟩,
  ⟨(1412,1453),[0]⟩,
  ⟨(1431,1436),[1, 7]⟩,
  ⟨(1431,1441),[3]⟩,
  ⟨(1527,1585),[13]⟩,
  ⟨(1544,1585),[44]⟩,
  ⟨(1544,1597),[18]⟩,
  ⟨(1546,1602),[40]⟩,
  ⟨(1549,1609),[6]⟩,
  ⟨(1558,1597),[50]⟩,
  ⟨(1715,1769),[16]⟩,
  ⟨(1716,1780),[2]⟩,
  ⟨(1717,1769),[36]⟩,
  ⟨(1734,1764),[43]⟩,
  ⟨(1751,1752),[5, 11]⟩,
  ⟨(1855,1871),[31]⟩,
  ⟨(1860,1876),[8]⟩,
  ⟨(1877,1878),[19]⟩,
  ⟨(1906,1907),[56]⟩,
  ⟨(2326,2386),[9]⟩,
  ⟨(2333,2365),[30]⟩,
  ⟨(2340,2442),[51]⟩,
  ⟨(2348,2415),[14]⟩,
  ⟨(2352,2401),[33, 41]⟩,
  ⟨(2353,2398),[22]⟩,
  ⟨(2355,2369),[17, 23]⟩,
  ⟨(2357,2406),[4]⟩,
  ⟨(2359,2406),[53]⟩,
  ⟨(2384,2398),[46]⟩,
  ⟨(2492,2513),[48]⟩,
  ⟨(2494,2497),[27]⟩,
  ⟨(2509,2525),[39]⟩,
  ⟨(2643,2734),[37]⟩,
  ⟨(2655,2763),[54]⟩,
  ⟨(2659,2684),[45]⟩,
  ⟨(2659,2730),[10]⟩,
  ⟨(2660,2722),[20]⟩,
  ⟨(2664,2665),[24]⟩,
  ⟨(2664,2672),[35]⟩,
  ⟨(2664,2718),[28]⟩,
  ⟨(2667,2712),[38]⟩,
  ⟨(2669,2677),[12]⟩,
  ⟨(2676,2684),[21, 26]⟩,
  ⟨(2676,2701),[32]⟩,
  ⟨(2679,2717),[47, 55]⟩,
  ⟨(2686,2696),[42]⟩,
  ⟨(2705,2708),[52]⟩,
  ⟨(2705,2713),[49]⟩,
  ⟨(2762,2833),[25]⟩,
  ⟨(2792,2830),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1012
