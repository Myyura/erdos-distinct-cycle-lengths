module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1013
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 243), (242, 267), (266, 255), (310, 311), (314, 317), (338, 315), (301, 338), (314, 315), (308, 309), (314, 315), (314, 303), (314, 317), (338, 339), (314, 315), (314, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1413,1480),[1]⟩,
  ⟨(1427,1446),[15]⟩,
  ⟨(1437,1490),[0]⟩,
  ⟨(1446,1451),[29]⟩,
  ⟨(1463,1468),[3, 7]⟩,
  ⟨(1559,1564),[50]⟩,
  ⟨(1561,1566),[18]⟩,
  ⟨(1581,1586),[44]⟩,
  ⟨(1588,1593),[6]⟩,
  ⟨(1590,1599),[40]⟩,
  ⟨(1605,1624),[13]⟩,
  ⟨(1723,1777),[16]⟩,
  ⟨(1750,1754),[36]⟩,
  ⟨(1760,1764),[2]⟩,
  ⟨(1769,1823),[5]⟩,
  ⟨(1770,1788),[43]⟩,
  ⟨(1788,1798),[11]⟩,
  ⟨(1889,1909),[8]⟩,
  ⟨(1891,1911),[31]⟩,
  ⟨(1894,1898),[19]⟩,
  ⟨(1904,1908),[56]⟩,
  ⟨(2373,2419),[51]⟩,
  ⟨(2373,2443),[4]⟩,
  ⟨(2375,2421),[17]⟩,
  ⟨(2375,2445),[41]⟩,
  ⟨(2380,2382),[23]⟩,
  ⟨(2390,2392),[46]⟩,
  ⟨(2390,2406),[22]⟩,
  ⟨(2397,2409),[9]⟩,
  ⟨(2399,2407),[30]⟩,
  ⟨(2404,2416),[53]⟩,
  ⟨(2428,2430),[33]⟩,
  ⟨(2438,2440),[14]⟩,
  ⟨(2502,2514),[39]⟩,
  ⟨(2541,2549),[48]⟩,
  ⟨(2543,2555),[27]⟩,
  ⟨(2659,2730),[37]⟩,
  ⟨(2683,2740),[21]⟩,
  ⟨(2683,2744),[38]⟩,
  ⟨(2689,2700),[52]⟩,
  ⟨(2693,2754),[54]⟩,
  ⟨(2700,2713),[10]⟩,
  ⟨(2706,2707),[24]⟩,
  ⟨(2707,2754),[20]⟩,
  ⟨(2716,2717),[45]⟩,
  ⟨(2717,2764),[55]⟩,
  ⟨(2723,2724),[47]⟩,
  ⟨(2725,2726),[28, 32, 42]⟩,
  ⟨(2731,2740),[35]⟩,
  ⟨(2733,2748),[49]⟩,
  ⟨(2739,2750),[26]⟩,
  ⟨(2741,2754),[12]⟩,
  ⟨(2827,2840),[25]⟩,
  ⟨(2851,2874),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1013
