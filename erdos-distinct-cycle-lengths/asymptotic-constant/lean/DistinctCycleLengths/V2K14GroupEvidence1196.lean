module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1196
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 307), (290, 312), (314, 307), (314, 307), (182, 203), (213, 201), (194, 196), (322, 305), (315, 307), (314, 307), (314, 307), (312, 307), (317, 324), (317, 319), (312, 307)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1256),[15]⟩,
  ⟨(1232,1233),[28, 41]⟩,
  ⟨(1238,1266),[9]⟩,
  ⟨(1243,1266),[4]⟩,
  ⟨(1257,1258),[14]⟩,
  ⟨(1627,1631),[0, 16]⟩,
  ⟨(1630,1657),[35]⟩,
  ⟨(1631,1649),[1]⟩,
  ⟨(1633,1635),[7]⟩,
  ⟨(1637,1664),[44]⟩,
  ⟨(1640,1642),[2]⟩,
  ⟨(1640,1647),[11]⟩,
  ⟨(1642,1643),[3, 19]⟩,
  ⟨(1642,1664),[51]⟩,
  ⟨(1644,1655),[30]⟩,
  ⟨(2235,2246),[29, 42]⟩,
  ⟨(2237,2296),[49]⟩,
  ⟨(2242,2272),[8]⟩,
  ⟨(2244,2285),[48]⟩,
  ⟨(2247,2261),[32, 45]⟩,
  ⟨(2249,2261),[22]⟩,
  ⟨(2251,2267),[10, 24]⟩,
  ⟨(2251,2292),[31]⟩,
  ⟨(2255,2268),[12]⟩,
  ⟨(2256,2268),[18]⟩,
  ⟨(2256,2292),[38]⟩,
  ⟨(2258,2283),[43]⟩,
  ⟨(2259,2263),[17]⟩,
  ⟨(2261,2268),[25]⟩,
  ⟨(2263,2279),[39]⟩,
  ⟨(2265,2270),[13, 27]⟩,
  ⟨(2266,2306),[46]⟩,
  ⟨(2267,2278),[6]⟩,
  ⟨(2271,2282),[5]⟩,
  ⟨(2273,2291),[34]⟩,
  ⟨(2851,2924),[36]⟩,
  ⟨(2856,2900),[23]⟩,
  ⟨(2869,2889),[40, 53]⟩,
  ⟨(2870,2871),[37, 50]⟩,
  ⟨(2877,2907),[52]⟩,
  ⟨(2880,2934),[33]⟩,
  ⟨(2882,2883),[26]⟩,
  ⟨(2885,2910),[20]⟩,
  ⟨(2887,2919),[47]⟩,
  ⟨(2892,2895),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 54 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 54 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1196
