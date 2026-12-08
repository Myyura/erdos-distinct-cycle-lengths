module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1245
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 301), (270, 289), (311, 301), (273, 277), (308, 301), (268, 282), (230, 234), (320, 313), (301, 302), (273, 301), (291, 296), (304, 309), (291, 272), (280, 260), (261, 265)]
def word : Nat → Nat := fun i => (masks0_146[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1113),[17]⟩,
  ⟨(1140,1168),[14]⟩,
  ⟨(1151,1176),[1]⟩,
  ⟨(1156,1162),[0]⟩,
  ⟨(1188,1195),[37]⟩,
  ⟨(1405,1414),[26]⟩,
  ⟨(1414,1418),[9]⟩,
  ⟨(1671,1680),[3]⟩,
  ⟨(1705,1722),[2]⟩,
  ⟨(1710,1725),[38]⟩,
  ⟨(1719,1755),[48]⟩,
  ⟨(1741,1776),[15]⟩,
  ⟨(1918,1925),[25]⟩,
  ⟨(1923,1951),[42, 43]⟩,
  ⟨(1923,1980),[40]⟩,
  ⟨(1930,1947),[13]⟩,
  ⟨(1945,1963),[28, 29]⟩,
  ⟨(1983,2023),[11]⟩,
  ⟨(1994,1995),[32, 33]⟩,
  ⟨(1994,2024),[30]⟩,
  ⟨(2007,2047),[10]⟩,
  ⟨(2016,2021),[27]⟩,
  ⟨(2018,2022),[21]⟩,
  ⟨(2030,2049),[7]⟩,
  ⟨(2044,2054),[8]⟩,
  ⟨(2050,2058),[44]⟩,
  ⟨(2054,2073),[6]⟩,
  ⟨(2075,2094),[19]⟩,
  ⟨(2099,2118),[18]⟩,
  ⟨(2241,2285),[49]⟩,
  ⟨(2253,2307),[4]⟩,
  ⟨(2270,2274),[39]⟩,
  ⟨(2277,2331),[34]⟩,
  ⟨(2295,2322),[16]⟩,
  ⟨(2539,2582),[41]⟩,
  ⟨(2541,2549),[23]⟩,
  ⟨(2544,2565),[24]⟩,
  ⟨(2556,2587),[12]⟩,
  ⟨(2565,2573),[22]⟩,
  ⟨(2598,2599),[46, 47]⟩,
  ⟨(2610,2626),[31]⟩,
  ⟨(2648,2658),[20]⟩,
  ⟨(2652,2674),[45]⟩,
  ⟨(2799,2861),[35]⟩,
  ⟨(2801,2834),[50]⟩,
  ⟨(2807,2853),[5]⟩,
  ⟨(2864,2870),[51]⟩,
  ⟨(2904,2913),[36]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1245
