module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1408
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(266, 267), (242, 267), (266, 255), (314, 315), (314, 315), (338, 291), (302, 291), (314, 315), (314, 315), (314, 291), (314, 303), (314, 315), (338, 339), (314, 339), (314, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1431,1474),[29]⟩,
  ⟨(1438,1443),[0]⟩,
  ⟨(1438,1479),[1]⟩,
  ⟨(1443,1474),[7]⟩,
  ⟨(1455,1474),[15]⟩,
  ⟨(1491,1498),[3]⟩,
  ⟨(1491,1582),[44]⟩,
  ⟨(1539,1570),[50]⟩,
  ⟨(1570,1587),[18]⟩,
  ⟨(1575,1594),[40]⟩,
  ⟨(1575,1606),[13]⟩,
  ⟨(1594,1623),[6]⟩,
  ⟨(1722,1788),[43]⟩,
  ⟨(1752,1758),[16]⟩,
  ⟨(1758,1788),[36]⟩,
  ⟨(1776,1806),[5]⟩,
  ⟨(1788,1806),[2]⟩,
  ⟨(1794,1812),[11]⟩,
  ⟨(1842,1896),[8, 31]⟩,
  ⟨(1902,1908),[19, 56]⟩,
  ⟨(2340,2428),[30]⟩,
  ⟨(2352,2380),[51]⟩,
  ⟨(2380,2400),[17]⟩,
  ⟨(2388,2416),[23, 46]⟩,
  ⟨(2388,2428),[9]⟩,
  ⟨(2388,2440),[33]⟩,
  ⟨(2400,2440),[53]⟩,
  ⟨(2404,2424),[4, 41]⟩,
  ⟨(2436,2440),[14]⟩,
  ⟨(2440,2448),[22]⟩,
  ⟨(2484,2548),[27, 48]⟩,
  ⟨(2512,2520),[39]⟩,
  ⟨(2667,2742),[24, 45]⟩,
  ⟨(2691,2694),[37]⟩,
  ⟨(2694,2703),[38]⟩,
  ⟨(2703,2718),[54]⟩,
  ⟨(2703,2730),[32]⟩,
  ⟨(2703,2754),[47]⟩,
  ⟨(2703,2766),[12, 35]⟩,
  ⟨(2715,2718),[20, 55]⟩,
  ⟨(2715,2730),[52]⟩,
  ⟨(2715,2754),[26, 49]⟩,
  ⟨(2718,2751),[21]⟩,
  ⟨(2730,2739),[10]⟩,
  ⟨(2751,2754),[28, 42]⟩,
  ⟨(2787,2862),[34]⟩,
  ⟨(2799,2838),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1408
