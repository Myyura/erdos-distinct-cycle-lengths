module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R985
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 271), (265, 269), (278, 282), (265, 269), (290, 294), (342, 347), (302, 294), (338, 318), (295, 276), (265, 269), (306, 311), (289, 293), (265, 269), (297, 254), (265, 281)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1117,1195),[28]⟩,
  ⟨(1134,1138),[6]⟩,
  ⟨(1141,1158),[12]⟩,
  ⟨(1150,1158),[3]⟩,
  ⟨(1198,1204),[0]⟩,
  ⟨(1404,1425),[26]⟩,
  ⟨(1408,1422),[25]⟩,
  ⟨(1631,1677),[32]⟩,
  ⟨(1719,1720),[15]⟩,
  ⟨(1719,1732),[18]⟩,
  ⟨(1734,1748),[7]⟩,
  ⟨(1763,1809),[29]⟩,
  ⟨(1924,1929),[27]⟩,
  ⟨(1924,1941),[35]⟩,
  ⟨(1932,1951),[5]⟩,
  ⟨(1944,1951),[11]⟩,
  ⟨(1956,1999),[2]⟩,
  ⟨(1960,1978),[17]⟩,
  ⟨(1968,1999),[9]⟩,
  ⟨(1975,1993),[47]⟩,
  ⟨(1980,2021),[4]⟩,
  ⟨(2004,2069),[1]⟩,
  ⟨(2008,2025),[34]⟩,
  ⟨(2008,2048),[16]⟩,
  ⟨(2011,2041),[40]⟩,
  ⟨(2017,2023),[50]⟩,
  ⟨(2020,2050),[21]⟩,
  ⟨(2032,2037),[30]⟩,
  ⟨(2044,2096),[24]⟩,
  ⟨(2059,2065),[42]⟩,
  ⟨(2059,2077),[46]⟩,
  ⟨(2101,2107),[49]⟩,
  ⟨(2201,2238),[44]⟩,
  ⟨(2277,2291),[33]⟩,
  ⟨(2294,2297),[22]⟩,
  ⟨(2313,2339),[36]⟩,
  ⟨(2319,2342),[19]⟩,
  ⟨(2531,2545),[41]⟩,
  ⟨(2541,2552),[31]⟩,
  ⟨(2552,2553),[38]⟩,
  ⟨(2569,2579),[43]⟩,
  ⟨(2572,2606),[14]⟩,
  ⟨(2580,2625),[10]⟩,
  ⟨(2604,2673),[8]⟩,
  ⟨(2620,2676),[13]⟩,
  ⟨(2636,2637),[37]⟩,
  ⟨(2656,2724),[20]⟩,
  ⟨(2775,2816),[51]⟩,
  ⟨(2821,2827),[39]⟩,
  ⟨(2847,2852),[45]⟩,
  ⟨(2897,2904),[23]⟩,
  ⟨(2907,2924),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R985
