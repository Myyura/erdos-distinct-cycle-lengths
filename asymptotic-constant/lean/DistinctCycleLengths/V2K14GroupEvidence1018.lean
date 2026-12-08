module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1018
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(325, 296), (280, 330), (292, 294), (275, 267), (280, 282), (321, 275), (256, 258), (280, 282), (317, 281), (265, 280), (285, 293), (268, 258), (256, 306), (314, 321), (272, 296)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1123,1178),[27]⟩,
  ⟨(1130,1151),[42]⟩,
  ⟨(1145,1173),[28]⟩,
  ⟨(1156,1159),[2]⟩,
  ⟨(1168,1169),[0]⟩,
  ⟨(1408,1418),[3]⟩,
  ⟨(1415,1417),[7]⟩,
  ⟨(1654,1692),[26]⟩,
  ⟨(1664,1749),[29]⟩,
  ⟨(1704,1722),[41]⟩,
  ⟨(1732,1784),[1]⟩,
  ⟨(1743,1766),[14]⟩,
  ⟨(1916,1936),[22]⟩,
  ⟨(1916,1937),[36]⟩,
  ⟨(1926,1995),[47]⟩,
  ⟨(1928,2002),[35]⟩,
  ⟨(1933,2012),[6]⟩,
  ⟨(1943,2071),[33]⟩,
  ⟨(1948,1981),[21]⟩,
  ⟨(1962,2069),[32]⟩,
  ⟨(1964,2040),[37]⟩,
  ⟨(1984,1999),[43]⟩,
  ⟨(1984,2019),[23]⟩,
  ⟨(1995,2002),[8]⟩,
  ⟨(1998,2024),[5]⟩,
  ⟨(2003,2057),[31]⟩,
  ⟨(2004,2077),[19]⟩,
  ⟨(2017,2022),[4]⟩,
  ⟨(2023,2075),[18]⟩,
  ⟨(2043,2105),[9]⟩,
  ⟨(2055,2064),[10]⟩,
  ⟨(2063,2064),[17]⟩,
  ⟨(2235,2236),[40]⟩,
  ⟨(2268,2279),[25]⟩,
  ⟨(2279,2313),[30]⟩,
  ⟨(2285,2319),[15]⟩,
  ⟨(2319,2335),[12]⟩,
  ⟨(2511,2575),[48]⟩,
  ⟨(2524,2578),[46]⟩,
  ⟨(2528,2651),[34]⟩,
  ⟨(2568,2649),[38]⟩,
  ⟨(2573,2635),[50]⟩,
  ⟨(2588,2608),[44]⟩,
  ⟨(2588,2628),[24]⟩,
  ⟨(2589,2590),[45]⟩,
  ⟨(2589,2657),[20]⟩,
  ⟨(2614,2623),[49]⟩,
  ⟨(2774,2849),[51]⟩,
  ⟨(2812,2860),[39]⟩,
  ⟨(2838,2911),[13]⟩,
  ⟨(2849,2850),[11]⟩,
  ⟨(2883,2900),[16]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1018
