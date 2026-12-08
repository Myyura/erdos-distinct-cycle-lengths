module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1557
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(315, 308), (268, 272), (267, 272), (262, 269), (260, 265), (266, 274), (268, 272), (265, 267), (264, 268), (321, 315), (315, 310), (261, 265), (267, 273), (317, 310), (312, 308)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1153,1154),[0]⟩,
  ⟨(1158,1160),[28]⟩,
  ⟨(1158,1161),[2]⟩,
  ⟨(1164,1166),[29]⟩,
  ⟨(1166,1167),[43]⟩,
  ⟨(1627,1644),[22]⟩,
  ⟨(1634,1652),[7]⟩,
  ⟨(1634,1654),[4]⟩,
  ⟨(1634,1656),[36]⟩,
  ⟨(1635,1652),[5]⟩,
  ⟨(1638,1659),[8]⟩,
  ⟨(1644,1661),[3]⟩,
  ⟨(1647,1665),[9]⟩,
  ⟨(1651,1673),[18]⟩,
  ⟨(1656,1671),[32]⟩,
  ⟨(1687,1696),[27]⟩,
  ⟨(1690,1701),[30]⟩,
  ⟨(1691,1695),[1]⟩,
  ⟨(1691,1700),[15]⟩,
  ⟨(1697,1704),[42]⟩,
  ⟨(2215,2237),[16]⟩,
  ⟨(2217,2233),[26]⟩,
  ⟨(2221,2238),[13]⟩,
  ⟨(2224,2242),[41]⟩,
  ⟨(2227,2243),[31]⟩,
  ⟨(2260,2266),[25]⟩,
  ⟨(2261,2267),[23]⟩,
  ⟨(2267,2274),[10]⟩,
  ⟨(2267,2278),[39]⟩,
  ⟨(2268,2279),[37]⟩,
  ⟨(2269,2270),[48]⟩,
  ⟨(2269,2275),[6]⟩,
  ⟨(2270,2273),[24]⟩,
  ⟨(2271,2282),[19]⟩,
  ⟨(2271,2286),[45]⟩,
  ⟨(2272,2280),[20]⟩,
  ⟨(2272,2284),[46]⟩,
  ⟨(2273,2277),[49]⟩,
  ⟨(2276,2280),[33]⟩,
  ⟨(2276,2287),[21]⟩,
  ⟨(2277,2278),[34]⟩,
  ⟨(2277,2285),[38]⟩,
  ⟨(2281,2285),[35]⟩,
  ⟨(2281,2293),[44]⟩,
  ⟨(2282,2283),[50]⟩,
  ⟨(2648,2697),[11]⟩,
  ⟨(2745,2775),[14]⟩,
  ⟨(2748,2776),[12]⟩,
  ⟨(2752,2779),[17]⟩,
  ⟨(2753,2781),[52]⟩,
  ⟨(2754,2779),[40]⟩,
  ⟨(2892,2902),[51]⟩,
  ⟨(2906,2907),[47]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1557
