module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1379
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 284), (224, 222), (307, 308), (307, 308), (283, 284), (307, 308), (283, 284), (283, 284), (283, 284), (244, 243), (283, 284), (283, 284), (283, 284), (307, 308), (267, 266)]
def word : Nat → Nat := fun i => (masks0_118[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1121,1122),[14]⟩,
  ⟨(1140,1142),[0, 6]⟩,
  ⟨(1141,1143),[28]⟩,
  ⟨(1180,1184),[7]⟩,
  ⟨(1623,1624),[4]⟩,
  ⟨(1624,1625),[26]⟩,
  ⟨(1643,1645),[46]⟩,
  ⟨(1648,1649),[40]⟩,
  ⟨(1663,1666),[1, 3, 11]⟩,
  ⟨(1667,1669),[30]⟩,
  ⟨(1683,1687),[38, 45, 51]⟩,
  ⟨(1687,1690),[19]⟩,
  ⟨(1706,1710),[8]⟩,
  ⟨(1722,1728),[23]⟩,
  ⟨(1746,1752),[5]⟩,
  ⟨(2174,2175),[42]⟩,
  ⟨(2198,2199),[27, 32, 34]⟩,
  ⟨(2213,2216),[20]⟩,
  ⟨(2214,2217),[47]⟩,
  ⟨(2237,2240),[2, 10, 12]⟩,
  ⟨(2238,2241),[31, 33, 36]⟩,
  ⟨(2257,2261),[39, 44, 52]⟩,
  ⟨(2273,2279),[29]⟩,
  ⟨(2277,2282),[9]⟩,
  ⟨(2296,2302),[18, 22, 24]⟩,
  ⟨(2297,2303),[43]⟩,
  ⟨(2312,2320),[13]⟩,
  ⟨(2336,2344),[15, 17, 21]⟩,
  ⟨(2732,2737),[49]⟩,
  ⟨(2740,2743),[48, 50]⟩,
  ⟨(2780,2785),[41]⟩,
  ⟨(2812,2815),[37]⟩,
  ⟨(2819,2826),[25]⟩,
  ⟨(2839,2847),[35]⟩,
  ⟨(2910,2918),[16]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1379
