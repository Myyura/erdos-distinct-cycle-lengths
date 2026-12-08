module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1125
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(291, 274), (293, 321), (305, 275), (268, 285), (322, 321), (280, 256), (291, 295), (278, 297), (279, 263), (293, 273), (268, 273), (293, 297), (287, 254), (244, 273), (326, 319)]
def word : Nat → Nat := fun i => (masks0_120[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1205),[3]⟩,
  ⟨(1130,1143),[34]⟩,
  ⟨(1133,1164),[1]⟩,
  ⟨(1133,1176),[0]⟩,
  ⟨(1136,1176),[14]⟩,
  ⟨(1409,1425),[26]⟩,
  ⟨(1416,1418),[25]⟩,
  ⟨(1658,1697),[15]⟩,
  ⟨(1707,1727),[2]⟩,
  ⟨(1712,1723),[46]⟩,
  ⟨(1728,1738),[4]⟩,
  ⟨(1737,1761),[35]⟩,
  ⟨(1911,1942),[24]⟩,
  ⟨(1921,1941),[44]⟩,
  ⟨(1931,1972),[28]⟩,
  ⟨(1939,2005),[22]⟩,
  ⟨(1949,2004),[42]⟩,
  ⟨(1952,1975),[45]⟩,
  ⟨(1957,1985),[32]⟩,
  ⟨(1962,2006),[29]⟩,
  ⟨(1982,1993),[6]⟩,
  ⟨(1985,2048),[30]⟩,
  ⟨(1988,2019),[33]⟩,
  ⟨(2005,2020),[9]⟩,
  ⟨(2005,2026),[18]⟩,
  ⟨(2015,2025),[38]⟩,
  ⟨(2018,2046),[13]⟩,
  ⟨(2030,2041),[27]⟩,
  ⟨(2032,2049),[21]⟩,
  ⟨(2034,2063),[23]⟩,
  ⟨(2040,2088),[7]⟩,
  ⟨(2084,2100),[19]⟩,
  ⟨(2194,2284),[49]⟩,
  ⟨(2220,2272),[16]⟩,
  ⟨(2281,2322),[5]⟩,
  ⟨(2311,2312),[36]⟩,
  ⟨(2319,2341),[47]⟩,
  ⟨(2515,2529),[8]⟩,
  ⟨(2527,2573),[20]⟩,
  ⟨(2537,2572),[40]⟩,
  ⟨(2541,2542),[12]⟩,
  ⟨(2568,2606),[41]⟩,
  ⟨(2569,2605),[10]⟩,
  ⟨(2570,2620),[43]⟩,
  ⟨(2606,2664),[31]⟩,
  ⟨(2636,2641),[39]⟩,
  ⟨(2663,2664),[11]⟩,
  ⟨(2801,2902),[50]⟩,
  ⟨(2807,2808),[51]⟩,
  ⟨(2814,2815),[17]⟩,
  ⟨(2885,2907),[37]⟩,
  ⟨(2892,2893),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1125
