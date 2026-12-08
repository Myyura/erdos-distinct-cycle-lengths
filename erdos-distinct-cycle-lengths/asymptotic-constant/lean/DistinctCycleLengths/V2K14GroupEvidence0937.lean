module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R937
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 306), (281, 282), (266, 264), (281, 282), (281, 282), (263, 262), (281, 282), (281, 282), (281, 282), (293, 294), (281, 282), (281, 282), (281, 282), (281, 282), (289, 290)]
def word : Nat → Nat := fun i => (masks0_120[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1109,1110),[1]⟩,
  ⟨(1114,1116),[0]⟩,
  ⟨(1124,1128),[14]⟩,
  ⟨(1133,1134),[3]⟩,
  ⟨(1136,1140),[34]⟩,
  ⟨(1413,1418),[25]⟩,
  ⟨(1423,1426),[26]⟩,
  ⟨(1661,1662),[2]⟩,
  ⟨(1688,1692),[35]⟩,
  ⟨(1695,1698),[15]⟩,
  ⟨(1698,1704),[46]⟩,
  ⟨(1710,1716),[4]⟩,
  ⟨(1934,1936),[22]⟩,
  ⟨(1946,1948),[30, 42]⟩,
  ⟨(1949,1954),[24]⟩,
  ⟨(1960,1964),[23]⟩,
  ⟨(1961,1966),[32, 44]⟩,
  ⟨(1970,1972),[28]⟩,
  ⟨(1973,1978),[6, 18]⟩,
  ⟨(1975,1982),[13]⟩,
  ⟨(1984,1988),[9, 21]⟩,
  ⟨(1985,1990),[38]⟩,
  ⟨(1987,1994),[33, 45]⟩,
  ⟨(1996,2000),[29]⟩,
  ⟨(1999,2006),[7, 19]⟩,
  ⟨(2011,2018),[27]⟩,
  ⟨(2235,2238),[36]⟩,
  ⟨(2250,2256),[47]⟩,
  ⟨(2262,2268),[5]⟩,
  ⟨(2269,2274),[49]⟩,
  ⟨(2272,2280),[16]⟩,
  ⟨(2496,2500),[10]⟩,
  ⟨(2511,2518),[12]⟩,
  ⟨(2520,2524),[8, 20]⟩,
  ⟨(2522,2528),[11]⟩,
  ⟨(2532,2536),[40]⟩,
  ⟨(2534,2540),[31, 43]⟩,
  ⟨(2558,2564),[41]⟩,
  ⟨(2573,2582),[39]⟩,
  ⟨(2797,2802),[48]⟩,
  ⟨(2821,2826),[50]⟩,
  ⟨(2824,2832),[17]⟩,
  ⟨(2836,2844),[37]⟩,
  ⟨(2846,2856),[51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R937
