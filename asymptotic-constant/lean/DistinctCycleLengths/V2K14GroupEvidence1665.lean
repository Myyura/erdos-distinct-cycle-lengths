module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1665
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(231, 251), (290, 287), (292, 292), (307, 306), (287, 283), (288, 290), (304, 297), (306, 304), (296, 294), (295, 296), (294, 294), (296, 294), (280, 261), (261, 254), (290, 299)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1120),[12]⟩,
  ⟨(1148,1158),[28]⟩,
  ⟨(1154,1180),[3]⟩,
  ⟨(1170,1182),[6]⟩,
  ⟨(1178,1180),[0]⟩,
  ⟨(1402,1421),[25]⟩,
  ⟨(1411,1430),[26]⟩,
  ⟨(1694,1726),[32]⟩,
  ⟨(1702,1706),[18]⟩,
  ⟨(1708,1710),[15]⟩,
  ⟨(1740,1744),[29]⟩,
  ⟨(1752,1756),[7]⟩,
  ⟨(1920,1933),[4]⟩,
  ⟨(1932,1943),[5]⟩,
  ⟨(1934,1937),[11]⟩,
  ⟨(1972,1977),[30]⟩,
  ⟨(1972,2001),[16]⟩,
  ⟨(1979,1986),[1]⟩,
  ⟨(1983,2000),[9]⟩,
  ⟨(1984,2011),[17]⟩,
  ⟨(1984,2019),[24]⟩,
  ⟨(1989,1998),[2]⟩,
  ⟨(2007,2032),[35]⟩,
  ⟨(2013,2026),[34]⟩,
  ⟨(2013,2030),[27]⟩,
  ⟨(2024,2045),[42]⟩,
  ⟨(2034,2041),[21]⟩,
  ⟨(2036,2063),[49]⟩,
  ⟨(2042,2057),[50]⟩,
  ⟨(2048,2053),[40]⟩,
  ⟨(2060,2071),[46]⟩,
  ⟨(2065,2066),[47]⟩,
  ⟨(2248,2256),[44]⟩,
  ⟨(2272,2292),[19]⟩,
  ⟨(2286,2312),[33]⟩,
  ⟨(2294,2308),[22]⟩,
  ⟨(2316,2318),[36]⟩,
  ⟨(2516,2535),[10]⟩,
  ⟨(2568,2579),[37]⟩,
  ⟨(2572,2579),[31]⟩,
  ⟨(2573,2574),[38]⟩,
  ⟨(2581,2582),[8]⟩,
  ⟨(2604,2621),[13]⟩,
  ⟨(2616,2631),[14]⟩,
  ⟨(2616,2639),[20]⟩,
  ⟨(2624,2647),[43]⟩,
  ⟨(2648,2655),[41]⟩,
  ⟨(2834,2854),[51]⟩,
  ⟨(2838,2852),[48]⟩,
  ⟨(2840,2842),[45]⟩,
  ⟨(2862,2886),[39]⟩,
  ⟨(2878,2880),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1665
