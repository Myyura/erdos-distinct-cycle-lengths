module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1246
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 311), (270, 289), (311, 301), (273, 277), (308, 301), (273, 277), (225, 229), (320, 313), (301, 302), (273, 301), (291, 296), (304, 309), (296, 277), (280, 260), (261, 265)]
def word : Nat → Nat := fun i => (masks0_146[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1113),[17]⟩,
  ⟨(1145,1163),[14]⟩,
  ⟨(1156,1162),[0]⟩,
  ⟨(1161,1176),[1]⟩,
  ⟨(1193,1200),[37]⟩,
  ⟨(1400,1419),[26]⟩,
  ⟨(1413,1419),[9]⟩,
  ⟨(1675,1676),[3]⟩,
  ⟨(1714,1750),[48]⟩,
  ⟨(1715,1722),[2]⟩,
  ⟨(1715,1730),[38]⟩,
  ⟨(1746,1781),[15]⟩,
  ⟨(1913,1930),[25]⟩,
  ⟨(1923,1941),[42, 43]⟩,
  ⟨(1923,1980),[40]⟩,
  ⟨(1930,1947),[13]⟩,
  ⟨(1940,1958),[28, 29]⟩,
  ⟨(1993,2023),[11]⟩,
  ⟨(1995,2004),[32, 33]⟩,
  ⟨(2004,2034),[30]⟩,
  ⟨(2016,2021),[27]⟩,
  ⟨(2017,2047),[10]⟩,
  ⟨(2018,2022),[21]⟩,
  ⟨(2035,2054),[7]⟩,
  ⟨(2039,2059),[8]⟩,
  ⟨(2059,2078),[6]⟩,
  ⟨(2063,2065),[44]⟩,
  ⟨(2085,2094),[19]⟩,
  ⟨(2109,2118),[18]⟩,
  ⟨(2236,2280),[49]⟩,
  ⟨(2258,2312),[4]⟩,
  ⟨(2275,2289),[39]⟩,
  ⟨(2277,2321),[34]⟩,
  ⟨(2300,2327),[16]⟩,
  ⟨(2539,2570),[24]⟩,
  ⟨(2539,2582),[41]⟩,
  ⟨(2546,2554),[23]⟩,
  ⟨(2556,2587),[12]⟩,
  ⟨(2570,2578),[22]⟩,
  ⟨(2603,2604),[46, 47]⟩,
  ⟨(2620,2636),[31]⟩,
  ⟨(2648,2658),[20]⟩,
  ⟨(2667,2679),[45]⟩,
  ⟨(2796,2839),[50]⟩,
  ⟨(2799,2851),[35]⟩,
  ⟨(2812,2858),[5]⟩,
  ⟨(2874,2880),[51]⟩,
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1246
