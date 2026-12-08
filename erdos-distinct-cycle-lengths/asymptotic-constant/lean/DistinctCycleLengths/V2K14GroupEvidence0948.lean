module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R948
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(239, 246), (293, 294), (293, 294), (293, 294), (290, 290), (293, 294), (285, 286), (293, 294), (293, 294), (293, 294), (293, 294), (261, 262), (293, 294), (275, 270), (293, 294)]
def word : Nat → Nat := fun i => (masks0_148[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1115,1124),[2]⟩,
  ⟨(1140,1144),[48]⟩,
  ⟨(1148,1151),[1]⟩,
  ⟨(1164,1168),[15]⟩,
  ⟨(1172,1176),[0]⟩,
  ⟨(1403,1414),[26]⟩,
  ⟨(1414,1415),[12]⟩,
  ⟨(1686,1692),[4]⟩,
  ⟨(1701,1712),[3]⟩,
  ⟨(1704,1705),[49]⟩,
  ⟨(1718,1724),[35]⟩,
  ⟨(1750,1756),[14]⟩,
  ⟨(1936,1942),[20]⟩,
  ⟨(1944,1950),[8, 9]⟩,
  ⟨(1957,1970),[18]⟩,
  ⟨(1965,1978),[6, 7]⟩,
  ⟨(1968,1974),[28]⟩,
  ⟨(1989,2002),[27]⟩,
  ⟨(1993,1994),[24, 25]⟩,
  ⟨(1997,2010),[40, 41]⟩,
  ⟨(2001,2002),[13]⟩,
  ⟨(2016,2022),[10]⟩,
  ⟨(2025,2026),[32, 33]⟩,
  ⟨(2033,2034),[46]⟩,
  ⟨(2040,2046),[30, 31]⟩,
  ⟨(2048,2054),[44]⟩,
  ⟨(2240,2248),[50]⟩,
  ⟨(2272,2280),[5]⟩,
  ⟨(2279,2292),[16]⟩,
  ⟨(2283,2284),[37]⟩,
  ⟨(2304,2312),[34]⟩,
  ⟨(2522,2530),[21]⟩,
  ⟨(2543,2558),[19]⟩,
  ⟨(2554,2562),[29]⟩,
  ⟨(2562,2570),[42, 43]⟩,
  ⟨(2594,2602),[22, 23]⟩,
  ⟨(2602,2610),[11]⟩,
  ⟨(2619,2622),[47]⟩,
  ⟨(2634,2642),[45]⟩,
  ⟨(2818,2828),[39]⟩,
  ⟨(2826,2836),[51]⟩,
  ⟨(2833,2848),[38]⟩,
  ⟨(2850,2860),[17]⟩,
  ⟨(2869,2872),[36]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R948
