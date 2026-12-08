module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1556
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(320, 315), (261, 264), (256, 265), (259, 269), (263, 268), (262, 269), (263, 264), (260, 267), (264, 269), (318, 318), (318, 316), (261, 267), (262, 269), (322, 314), (321, 315)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1158,1166),[29]⟩,
  ⟨(1158,1170),[43]⟩,
  ⟨(1160,1163),[0]⟩,
  ⟨(1162,1170),[2]⟩,
  ⟨(1163,1166),[28]⟩,
  ⟨(1620,1647),[32]⟩,
  ⟨(1620,1649),[3]⟩,
  ⟨(1622,1647),[18]⟩,
  ⟨(1625,1643),[9]⟩,
  ⟨(1625,1649),[8]⟩,
  ⟨(1625,1656),[22]⟩,
  ⟨(1627,1660),[36]⟩,
  ⟨(1628,1652),[4]⟩,
  ⟨(1630,1656),[5]⟩,
  ⟨(1631,1652),[7]⟩,
  ⟨(1678,1699),[30]⟩,
  ⟨(1680,1700),[15]⟩,
  ⟨(1685,1704),[42]⟩,
  ⟨(1688,1695),[1]⟩,
  ⟨(1689,1700),[27]⟩,
  ⟨(2200,2233),[16]⟩,
  ⟨(2206,2231),[31]⟩,
  ⟨(2207,2233),[26]⟩,
  ⟨(2207,2234),[13]⟩,
  ⟨(2211,2238),[41]⟩,
  ⟨(2258,2285),[44]⟩,
  ⟨(2259,2275),[50]⟩,
  ⟨(2259,2277),[24]⟩,
  ⟨(2259,2281),[49]⟩,
  ⟨(2259,2283),[23]⟩,
  ⟨(2261,2281),[38]⟩,
  ⟨(2261,2287),[37]⟩,
  ⟨(2264,2281),[35]⟩,
  ⟨(2264,2283),[6]⟩,
  ⟨(2265,2284),[48]⟩,
  ⟨(2266,2281),[21]⟩,
  ⟨(2266,2288),[45]⟩,
  ⟨(2267,2280),[25]⟩,
  ⟨(2268,2280),[33]⟩,
  ⟨(2268,2292),[46]⟩,
  ⟨(2269,2284),[39]⟩,
  ⟨(2270,2280),[19]⟩,
  ⟨(2270,2284),[34]⟩,
  ⟨(2272,2284),[20]⟩,
  ⟨(2273,2276),[10]⟩,
  ⟨(2611,2671),[11]⟩,
  ⟨(2725,2769),[52]⟩,
  ⟨(2727,2767),[14]⟩,
  ⟨(2728,2765),[17]⟩,
  ⟨(2729,2771),[40]⟩,
  ⟨(2733,2768),[12]⟩,
  ⟨(2902,2919),[47]⟩,
  ⟨(2907,2908),[51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1556
