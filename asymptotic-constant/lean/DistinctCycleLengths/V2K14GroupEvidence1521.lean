module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1521
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 305), (281, 285), (265, 263), (280, 282), (278, 280), (263, 263), (281, 279), (276, 281), (278, 282), (290, 293), (280, 284), (283, 284), (280, 282), (281, 282), (288, 291)]
def word : Nat → Nat := fun i => (masks0_120[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1109),[1]⟩,
  ⟨(1110,1115),[0]⟩,
  ⟨(1114,1127),[14]⟩,
  ⟨(1125,1130),[3]⟩,
  ⟨(1127,1140),[34]⟩,
  ⟨(1412,1423),[25]⟩,
  ⟨(1416,1428),[26]⟩,
  ⟨(1656,1666),[2]⟩,
  ⟨(1681,1691),[35]⟩,
  ⟨(1683,1697),[15]⟩,
  ⟨(1689,1705),[46]⟩,
  ⟨(1703,1713),[4]⟩,
  ⟨(1930,1943),[22]⟩,
  ⟨(1935,1951),[42]⟩,
  ⟨(1937,1948),[30]⟩,
  ⟨(1946,1956),[24]⟩,
  ⟨(1951,1964),[44]⟩,
  ⟨(1953,1961),[32]⟩,
  ⟨(1958,1968),[23]⟩,
  ⟨(1962,1967),[28]⟩,
  ⟨(1963,1982),[6]⟩,
  ⟨(1965,1983),[18]⟩,
  ⟨(1966,1982),[13]⟩,
  ⟨(1970,1991),[38]⟩,
  ⟨(1973,1995),[45]⟩,
  ⟨(1975,1988),[9]⟩,
  ⟨(1975,1992),[33]⟩,
  ⟨(1977,1989),[21]⟩,
  ⟨(1984,1998),[29]⟩,
  ⟨(1991,2007),[7]⟩,
  ⟨(1993,2008),[19]⟩,
  ⟨(2000,2017),[27]⟩,
  ⟨(2227,2242),[36]⟩,
  ⟨(2243,2256),[47]⟩,
  ⟨(2251,2270),[5]⟩,
  ⟨(2258,2275),[49]⟩,
  ⟨(2261,2280),[16]⟩,
  ⟨(2484,2502),[10]⟩,
  ⟨(2500,2515),[12]⟩,
  ⟨(2509,2521),[8]⟩,
  ⟨(2511,2522),[20]⟩,
  ⟨(2512,2527),[11]⟩,
  ⟨(2516,2530),[40]⟩,
  ⟨(2519,2540),[43]⟩,
  ⟨(2521,2537),[31]⟩,
  ⟨(2538,2561),[41]⟩,
  ⟨(2554,2580),[39]⟩,
  ⟨(2789,2807),[48]⟩,
  ⟨(2809,2837),[17]⟩,
  ⟨(2812,2826),[50]⟩,
  ⟨(2822,2846),[37]⟩,
  ⟨(2836,2858),[51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1521
