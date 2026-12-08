module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1480
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(241, 238), (292, 295), (296, 295), (294, 296), (293, 289), (298, 292), (295, 298), (294, 294), (280, 285), (297, 297), (295, 295), (294, 296), (278, 273), (263, 260), (295, 294)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1117,1125),[12]⟩,
  ⟨(1134,1136),[28]⟩,
  ⟨(1152,1159),[3]⟩,
  ⟨(1168,1169),[0]⟩,
  ⟨(1177,1184),[6]⟩,
  ⟨(1418,1422),[26]⟩,
  ⟨(1418,1425),[25]⟩,
  ⟨(1691,1698),[15]⟩,
  ⟨(1700,1705),[32]⟩,
  ⟨(1710,1711),[18]⟩,
  ⟨(1735,1742),[29]⟩,
  ⟨(1755,1757),[7]⟩,
  ⟨(1932,1945),[4]⟩,
  ⟨(1945,1960),[11]⟩,
  ⟨(1947,1957),[5]⟩,
  ⟨(1960,1962),[1]⟩,
  ⟨(1973,1977),[9]⟩,
  ⟨(1974,1975),[2]⟩,
  ⟨(1978,1993),[30]⟩,
  ⟨(1994,2003),[27]⟩,
  ⟨(1995,2002),[16]⟩,
  ⟨(1997,2001),[35]⟩,
  ⟨(1999,2003),[24]⟩,
  ⟨(2010,2014),[17]⟩,
  ⟨(2012,2015),[34]⟩,
  ⟨(2024,2028),[21]⟩,
  ⟨(2033,2034),[50]⟩,
  ⟨(2041,2050),[42]⟩,
  ⟨(2045,2051),[49]⟩,
  ⟨(2048,2052),[47]⟩,
  ⟨(2059,2065),[40]⟩,
  ⟨(2063,2066),[46]⟩,
  ⟨(2239,2244),[44]⟩,
  ⟨(2283,2285),[22]⟩,
  ⟨(2284,2288),[19]⟩,
  ⟨(2299,2313),[33]⟩,
  ⟨(2323,2329),[36]⟩,
  ⟨(2526,2538),[10]⟩,
  ⟨(2554,2555),[8]⟩,
  ⟨(2561,2568),[38]⟩,
  ⟨(2563,2565),[31]⟩,
  ⟨(2572,2586),[37]⟩,
  ⟨(2601,2605),[13]⟩,
  ⟨(2605,2606),[20]⟩,
  ⟨(2616,2617),[14]⟩,
  ⟨(2622,2626),[43]⟩,
  ⟨(2637,2644),[41]⟩,
  ⟨(2829,2833),[51]⟩,
  ⟨(2838,2852),[45]⟩,
  ⟨(2850,2862),[48]⟩,
  ⟨(2858,2861),[23]⟩,
  ⟨(2887,2900),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1480
