module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1555
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(320, 324), (274, 279), (276, 275), (267, 277), (275, 273), (276, 281), (281, 278), (278, 273), (272, 275), (328, 327), (326, 324), (273, 275), (271, 278), (325, 322), (329, 325)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1207),[29]⟩,
  ⟨(1195,1199),[28]⟩,
  ⟨(1197,1200),[0]⟩,
  ⟨(1200,1207),[2]⟩,
  ⟨(1205,1208),[43]⟩,
  ⟨(1688,1698),[5]⟩,
  ⟨(1690,1707),[7]⟩,
  ⟨(1691,1697),[22]⟩,
  ⟨(1691,1708),[36]⟩,
  ⟨(1693,1705),[3]⟩,
  ⟨(1700,1710),[8]⟩,
  ⟨(1701,1704),[4]⟩,
  ⟨(1704,1715),[18]⟩,
  ⟨(1705,1710),[9]⟩,
  ⟨(1708,1710),[32]⟩,
  ⟨(1741,1758),[15]⟩,
  ⟨(1747,1749),[1]⟩,
  ⟨(1749,1756),[30]⟩,
  ⟨(1751,1756),[42]⟩,
  ⟨(1752,1755),[27]⟩,
  ⟨(2284,2309),[13]⟩,
  ⟨(2294,2302),[26]⟩,
  ⟨(2298,2306),[31]⟩,
  ⟨(2301,2307),[16]⟩,
  ⟨(2308,2312),[41]⟩,
  ⟨(2338,2349),[6]⟩,
  ⟨(2339,2356),[20]⟩,
  ⟨(2340,2357),[46]⟩,
  ⟨(2341,2348),[23]⟩,
  ⟨(2341,2359),[37]⟩,
  ⟨(2343,2351),[34]⟩,
  ⟨(2345,2364),[44]⟩,
  ⟨(2346,2348),[24]⟩,
  ⟨(2346,2350),[48]⟩,
  ⟨(2346,2359),[38]⟩,
  ⟨(2347,2354),[25]⟩,
  ⟨(2349,2359),[21]⟩,
  ⟨(2352,2362),[19]⟩,
  ⟨(2353,2354),[35]⟩,
  ⟨(2353,2356),[49]⟩,
  ⟨(2353,2357),[10]⟩,
  ⟨(2353,2361),[50]⟩,
  ⟨(2353,2363),[45]⟩,
  ⟨(2354,2358),[39]⟩,
  ⟨(2356,2357),[33]⟩,
  ⟨(2743,2764),[11]⟩,
  ⟨(2841,2865),[12]⟩,
  ⟨(2843,2861),[52]⟩,
  ⟨(2844,2858),[14]⟩,
  ⟨(2850,2857),[17]⟩,
  ⟨(2850,2859),[40]⟩,
  ⟨(2990,3008),[47]⟩,
  ⟨(3000,3009),[51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1555
