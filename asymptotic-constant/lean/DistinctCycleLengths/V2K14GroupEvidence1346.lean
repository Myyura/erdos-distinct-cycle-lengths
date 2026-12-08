module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1346
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(268, 273), (317, 321), (293, 297), (268, 273), (317, 293), (275, 279), (267, 281), (281, 309), (303, 249), (292, 273), (244, 273), (268, 273), (277, 284), (292, 297), (343, 290)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1099,1188),[0]⟩,
  ⟨(1122,1136),[12]⟩,
  ⟨(1128,1168),[28]⟩,
  ⟨(1143,1159),[3]⟩,
  ⟨(1145,1172),[6]⟩,
  ⟨(1417,1424),[25]⟩,
  ⟨(1419,1420),[26]⟩,
  ⟨(1631,1709),[15]⟩,
  ⟨(1669,1749),[32]⟩,
  ⟨(1681,1714),[18]⟩,
  ⟨(1709,1799),[7]⟩,
  ⟨(1729,1750),[29]⟩,
  ⟨(1904,1972),[49]⟩,
  ⟨(1924,2035),[47]⟩,
  ⟨(1926,1936),[24]⟩,
  ⟨(1928,2035),[35]⟩,
  ⟨(1931,1945),[46]⟩,
  ⟨(1931,1949),[34]⟩,
  ⟨(1951,2008),[50]⟩,
  ⟨(1960,2058),[27]⟩,
  ⟨(1979,2036),[42]⟩,
  ⟨(1996,2049),[4]⟩,
  ⟨(2000,2001),[16]⟩,
  ⟨(2001,2004),[1]⟩,
  ⟨(2006,2009),[40]⟩,
  ⟨(2007,2058),[11]⟩,
  ⟨(2008,2013),[21]⟩,
  ⟨(2012,2013),[9]⟩,
  ⟨(2027,2032),[30]⟩,
  ⟨(2033,2043),[17]⟩,
  ⟨(2036,2044),[2]⟩,
  ⟨(2039,2081),[5]⟩,
  ⟨(2190,2287),[22]⟩,
  ⟨(2219,2237),[44]⟩,
  ⟨(2251,2335),[19]⟩,
  ⟨(2270,2331),[33]⟩,
  ⟨(2339,2361),[36]⟩,
  ⟨(2515,2527),[20]⟩,
  ⟨(2515,2531),[8]⟩,
  ⟨(2526,2560),[10]⟩,
  ⟨(2538,2562),[37]⟩,
  ⟨(2541,2642),[38]⟩,
  ⟨(2550,2644),[41]⟩,
  ⟨(2573,2665),[31]⟩,
  ⟨(2577,2617),[43]⟩,
  ⟨(2590,2591),[13]⟩,
  ⟨(2622,2634),[14]⟩,
  ⟨(2796,2797),[51]⟩,
  ⟨(2819,2820),[45]⟩,
  ⟨(2824,2844),[23]⟩,
  ⟨(2880,2942),[39]⟩,
  ⟨(2881,2897),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1346
