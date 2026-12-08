module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1264
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(253, 269), (278, 282), (289, 281), (318, 299), (302, 294), (306, 311), (285, 261), (265, 269), (267, 271), (265, 269), (290, 294), (338, 318), (307, 288), (289, 293), (265, 269)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1122,1138),[1]⟩,
  ⟨(1136,1195),[11]⟩,
  ⟨(1137,1167),[3]⟩,
  ⟨(1150,1158),[48]⟩,
  ⟨(1152,1169),[16]⟩,
  ⟨(1402,1417),[26]⟩,
  ⟨(1404,1423),[0]⟩,
  ⟨(1650,1677),[45]⟩,
  ⟨(1696,1721),[14]⟩,
  ⟨(1697,1748),[7]⟩,
  ⟨(1730,1731),[36]⟩,
  ⟨(1737,1783),[5]⟩,
  ⟨(1935,1952),[27]⟩,
  ⟨(1939,1951),[15]⟩,
  ⟨(1941,1948),[29]⟩,
  ⟨(1951,1963),[17]⟩,
  ⟨(1953,1960),[31]⟩,
  ⟨(1963,1999),[33]⟩,
  ⟨(1975,1993),[40]⟩,
  ⟨(1975,2011),[35]⟩,
  ⟨(1976,2034),[19]⟩,
  ⟨(1978,1989),[2]⟩,
  ⟨(1979,2012),[4]⟩,
  ⟨(1994,2000),[44]⟩,
  ⟨(2000,2082),[37]⟩,
  ⟨(2014,2045),[22]⟩,
  ⟨(2015,2072),[6]⟩,
  ⟨(2016,2051),[47]⟩,
  ⟨(2017,2023),[8]⟩,
  ⟨(2018,2048),[12]⟩,
  ⟨(2029,2035),[42]⟩,
  ⟨(2053,2083),[10]⟩,
  ⟨(2211,2230),[41]⟩,
  ⟨(2231,2249),[32]⟩,
  ⟨(2274,2283),[34]⟩,
  ⟨(2297,2364),[9]⟩,
  ⟨(2320,2357),[18]⟩,
  ⟨(2526,2552),[20]⟩,
  ⟨(2550,2600),[39]⟩,
  ⟨(2553,2576),[24]⟩,
  ⟨(2563,2564),[23]⟩,
  ⟨(2565,2588),[25]⟩,
  ⟨(2566,2568),[46]⟩,
  ⟨(2590,2617),[49]⟩,
  ⟨(2591,2640),[50]⟩,
  ⟨(2592,2614),[13]⟩,
  ⟨(2627,2700),[51]⟩,
  ⟨(2783,2793),[30]⟩,
  ⟨(2792,2802),[28]⟩,
  ⟨(2811,2846),[43]⟩,
  ⟨(2880,2938),[21]⟩,
  ⟨(2882,2935),[38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1264
