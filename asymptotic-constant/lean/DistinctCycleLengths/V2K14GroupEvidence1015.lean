module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1015
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 268), (317, 323), (292, 299), (317, 273), (293, 298), (274, 278), (265, 270), (293, 303), (293, 298), (259, 273), (269, 273), (271, 275), (269, 273), (269, 273), (344, 346)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1147),[28]⟩,
  ⟨(1123,1138),[12]⟩,
  ⟨(1145,1167),[6]⟩,
  ⟨(1147,1172),[3]⟩,
  ⟨(1176,1192),[0]⟩,
  ⟨(1415,1436),[26]⟩,
  ⟨(1422,1440),[25]⟩,
  ⟨(1684,1707),[18]⟩,
  ⟨(1688,1700),[32]⟩,
  ⟨(1689,1709),[15]⟩,
  ⟨(1704,1743),[29]⟩,
  ⟨(1791,1819),[7]⟩,
  ⟨(1900,1945),[49]⟩,
  ⟨(1910,1940),[24]⟩,
  ⟨(1936,1947),[34]⟩,
  ⟨(1940,1948),[46]⟩,
  ⟨(1973,2022),[42]⟩,
  ⟨(1974,2016),[30]⟩,
  ⟨(1983,2017),[16]⟩,
  ⟨(1984,2011),[4]⟩,
  ⟨(1998,2041),[50]⟩,
  ⟨(2007,2032),[11]⟩,
  ⟨(2016,2032),[1]⟩,
  ⟨(2017,2021),[40]⟩,
  ⟨(2025,2057),[17]⟩,
  ⟨(2026,2051),[5]⟩,
  ⟨(2032,2045),[35]⟩,
  ⟨(2036,2046),[47]⟩,
  ⟨(2037,2055),[9]⟩,
  ⟨(2041,2056),[21]⟩,
  ⟨(2051,2064),[27]⟩,
  ⟨(2056,2074),[2]⟩,
  ⟨(2230,2237),[44]⟩,
  ⟨(2258,2270),[22]⟩,
  ⟨(2284,2290),[33]⟩,
  ⟨(2319,2370),[36]⟩,
  ⟨(2330,2359),[19]⟩,
  ⟨(2485,2537),[37]⟩,
  ⟨(2495,2532),[10]⟩,
  ⟨(2537,2543),[8]⟩,
  ⟨(2541,2544),[20]⟩,
  ⟨(2583,2633),[38]⟩,
  ⟨(2601,2658),[43]⟩,
  ⟨(2602,2652),[31]⟩,
  ⟨(2617,2618),[13]⟩,
  ⟨(2649,2653),[41]⟩,
  ⟨(2658,2659),[14]⟩,
  ⟨(2798,2799),[51]⟩,
  ⟨(2826,2827),[45]⟩,
  ⟨(2858,2910),[48]⟩,
  ⟨(2905,2911),[39]⟩,
  ⟨(2910,2916),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1015
