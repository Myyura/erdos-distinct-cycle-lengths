module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1014
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 243), (242, 267), (266, 255), (314, 315), (314, 315), (338, 315), (297, 334), (314, 315), (314, 315), (314, 315), (314, 303), (314, 315), (338, 339), (314, 315), (314, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1409,1474),[1]⟩,
  ⟨(1431,1450),[15]⟩,
  ⟨(1433,1486),[0]⟩,
  ⟨(1450,1455),[29]⟩,
  ⟨(1467,1474),[3, 7]⟩,
  ⟨(1563,1570),[18, 50]⟩,
  ⟨(1577,1582),[44]⟩,
  ⟨(1594,1599),[6, 40]⟩,
  ⟨(1601,1618),[13]⟩,
  ⟨(1723,1777),[16]⟩,
  ⟨(1758,1764),[2, 36]⟩,
  ⟨(1770,1788),[43]⟩,
  ⟨(1771,1825),[5]⟩,
  ⟨(1788,1794),[11]⟩,
  ⟨(1891,1909),[8, 31]⟩,
  ⟨(1902,1908),[19, 56]⟩,
  ⟨(2375,2419),[17, 51]⟩,
  ⟨(2375,2443),[4, 41]⟩,
  ⟨(2388,2392),[23, 46]⟩,
  ⟨(2399,2407),[9, 30]⟩,
  ⟨(2400,2416),[22, 53]⟩,
  ⟨(2436,2440),[14, 33]⟩,
  ⟨(2512,2520),[39]⟩,
  ⟨(2543,2551),[27, 48]⟩,
  ⟨(2665,2734),[37]⟩,
  ⟨(2689,2746),[21, 38, 54]⟩,
  ⟨(2691,2706),[52]⟩,
  ⟨(2706,2715),[10]⟩,
  ⟨(2710,2713),[24, 45]⟩,
  ⟨(2713,2758),[20, 55]⟩,
  ⟨(2727,2730),[28, 32, 42, 47]⟩,
  ⟨(2737,2746),[12, 35]⟩,
  ⟨(2739,2754),[26, 49]⟩,
  ⟨(2833,2842),[25]⟩,
  ⟨(2857,2878),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1014
