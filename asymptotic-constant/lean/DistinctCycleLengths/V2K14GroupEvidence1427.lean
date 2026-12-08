module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1427
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 306), (281, 282), (266, 264), (281, 282), (281, 282), (281, 282), (281, 282), (293, 294), (281, 282), (281, 282), (263, 262), (281, 282), (281, 282), (281, 282), (289, 290)]
def word : Nat → Nat := fun i => (masks0_134[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1116),[24]⟩,
  ⟨(1124,1128),[11]⟩,
  ⟨(1133,1134),[3]⟩,
  ⟨(1136,1140),[30]⟩,
  ⟨(1148,1152),[28]⟩,
  ⟨(1398,1400),[0]⟩,
  ⟨(1399,1402),[14]⟩,
  ⟨(1671,1674),[32]⟩,
  ⟨(1676,1680),[20]⟩,
  ⟨(1688,1692),[48]⟩,
  ⟨(1695,1698),[7]⟩,
  ⟨(1722,1728),[1]⟩,
  ⟨(1934,1936),[19, 23]⟩,
  ⟨(1946,1948),[44, 47]⟩,
  ⟨(1949,1954),[42]⟩,
  ⟨(1960,1964),[12]⟩,
  ⟨(1961,1966),[25]⟩,
  ⟨(1970,1972),[17, 21]⟩,
  ⟨(1972,1976),[31]⟩,
  ⟨(1973,1978),[15]⟩,
  ⟨(1975,1982),[33, 36]⟩,
  ⟨(1984,1988),[29]⟩,
  ⟨(1985,1990),[40]⟩,
  ⟨(1987,1994),[6, 10]⟩,
  ⟨(1996,2000),[2]⟩,
  ⟨(1999,2006),[4, 8]⟩,
  ⟨(2233,2238),[35]⟩,
  ⟨(2245,2250),[5]⟩,
  ⟨(2247,2250),[16]⟩,
  ⟨(2250,2256),[45]⟩,
  ⟨(2274,2280),[22]⟩,
  ⟨(2511,2518),[51]⟩,
  ⟨(2520,2524),[46, 49]⟩,
  ⟨(2534,2540),[39]⟩,
  ⟨(2535,2542),[27]⟩,
  ⟨(2546,2552),[38]⟩,
  ⟨(2547,2554),[50]⟩,
  ⟨(2558,2564),[13]⟩,
  ⟨(2573,2582),[34, 37]⟩,
  ⟨(2785,2790),[43]⟩,
  ⟨(2797,2802),[26]⟩,
  ⟨(2807,2814),[9]⟩,
  ⟨(2821,2826),[41]⟩,
  ⟨(2836,2844),[18]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1427
