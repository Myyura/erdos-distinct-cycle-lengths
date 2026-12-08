module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1205
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(258, 259), (293, 268), (315, 316), (291, 303), (257, 258), (313, 325), (293, 294), (304, 291), (288, 273), (269, 270), (301, 300), (267, 292), (269, 270), (325, 324), (233, 282)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1121,1122),[3]⟩,
  ⟨(1127,1174),[0]⟩,
  ⟨(1131,1133),[12]⟩,
  ⟨(1158,1186),[28]⟩,
  ⟨(1168,1170),[6]⟩,
  ⟨(1395,1468),[25]⟩,
  ⟨(1424,1425),[26]⟩,
  ⟨(1669,1671),[18]⟩,
  ⟨(1698,1699),[32]⟩,
  ⟨(1709,1756),[7]⟩,
  ⟨(1737,1786),[29]⟩,
  ⟨(1738,1739),[15]⟩,
  ⟨(1906,1978),[47]⟩,
  ⟨(1921,1995),[35]⟩,
  ⟨(1924,2001),[11]⟩,
  ⟨(1925,1949),[27]⟩,
  ⟨(1928,1955),[5]⟩,
  ⟨(1931,1978),[50]⟩,
  ⟨(1941,1963),[30]⟩,
  ⟨(1977,2003),[4]⟩,
  ⟨(1978,2050),[21]⟩,
  ⟨(1991,2042),[46]⟩,
  ⟨(1993,2067),[9]⟩,
  ⟨(1997,2021),[2]⟩,
  ⟨(2006,2059),[34]⟩,
  ⟨(2016,2042),[49]⟩,
  ⟨(2029,2054),[17]⟩,
  ⟨(2039,2040),[40]⟩,
  ⟨(2040,2064),[42]⟩,
  ⟨(2043,2072),[1]⟩,
  ⟨(2056,2078),[24]⟩,
  ⟨(2076,2104),[16]⟩,
  ⟨(2210,2257),[19]⟩,
  ⟨(2250,2326),[33]⟩,
  ⟨(2276,2277),[22]⟩,
  ⟨(2315,2316),[44]⟩,
  ⟨(2319,2368),[36]⟩,
  ⟨(2460,2511),[38]⟩,
  ⟨(2464,2465),[31]⟩,
  ⟨(2540,2564),[41]⟩,
  ⟨(2545,2575),[37]⟩,
  ⟨(2564,2565),[43]⟩,
  ⟨(2585,2611),[10]⟩,
  ⟨(2612,2636),[14]⟩,
  ⟨(2639,2660),[20]⟩,
  ⟨(2654,2677),[8]⟩,
  ⟨(2658,2687),[13]⟩,
  ⟨(2817,2863),[23]⟩,
  ⟨(2820,2869),[48]⟩,
  ⟨(2832,2908),[39]⟩,
  ⟨(2853,2854),[51]⟩,
  ⟨(2867,2943),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1205
