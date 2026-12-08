module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1044
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 330), (276, 282), (290, 288), (305, 282), (241, 266), (267, 258), (281, 306), (298, 294), (315, 316), (257, 258), (281, 282), (279, 282), (281, 282), (281, 282), (287, 292)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1125),[3]⟩,
  ⟨(1126,1158),[6]⟩,
  ⟨(1141,1166),[12]⟩,
  ⟨(1150,1151),[28]⟩,
  ⟨(1150,1172),[0]⟩,
  ⟨(1409,1420),[25]⟩,
  ⟨(1410,1434),[26]⟩,
  ⟨(1671,1690),[29]⟩,
  ⟨(1680,1686),[32]⟩,
  ⟨(1687,1748),[18]⟩,
  ⟨(1714,1718),[7]⟩,
  ⟨(1758,1784),[15]⟩,
  ⟨(1911,1934),[46]⟩,
  ⟨(1916,1917),[40]⟩,
  ⟨(1944,1950),[42]⟩,
  ⟨(1944,1962),[49]⟩,
  ⟨(1949,1970),[30]⟩,
  ⟨(1965,1978),[47]⟩,
  ⟨(1972,1980),[21]⟩,
  ⟨(1976,2040),[5]⟩,
  ⟨(1977,2014),[17]⟩,
  ⟨(1985,2008),[24]⟩,
  ⟨(1988,2022),[11]⟩,
  ⟨(1990,1991),[16]⟩,
  ⟨(1990,2016),[4]⟩,
  ⟨(1998,2006),[50]⟩,
  ⟨(2004,2008),[34]⟩,
  ⟨(2044,2071),[1]⟩,
  ⟨(2048,2062),[35]⟩,
  ⟨(2050,2066),[27]⟩,
  ⟨(2050,2069),[9]⟩,
  ⟨(2057,2068),[2]⟩,
  ⟨(2200,2226),[33]⟩,
  ⟨(2235,2236),[36]⟩,
  ⟨(2275,2308),[19]⟩,
  ⟨(2320,2339),[44]⟩,
  ⟨(2330,2340),[22]⟩,
  ⟨(2523,2564),[37]⟩,
  ⟨(2533,2572),[41]⟩,
  ⟨(2540,2574),[14]⟩,
  ⟨(2548,2568),[20]⟩,
  ⟨(2550,2554),[13]⟩,
  ⟨(2564,2610),[10]⟩,
  ⟨(2565,2626),[31]⟩,
  ⟨(2566,2600),[43]⟩,
  ⟨(2577,2608),[38]⟩,
  ⟨(2638,2645),[8]⟩,
  ⟨(2764,2772),[39]⟩,
  ⟨(2796,2826),[48]⟩,
  ⟨(2859,2860),[45]⟩,
  ⟨(2885,2902),[51]⟩,
  ⟨(2900,2918),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1044
