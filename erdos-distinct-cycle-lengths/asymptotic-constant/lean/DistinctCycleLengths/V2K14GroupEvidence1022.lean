module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1022
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 285), (283, 279), (283, 279), (276, 279), (264, 322), (266, 313), (283, 279), (307, 255), (283, 279), (279, 323), (279, 275), (283, 279), (288, 274), (279, 299), (279, 270)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1156),[0]⟩,
  ⟨(1112,1166),[28]⟩,
  ⟨(1124,1127),[2]⟩,
  ⟨(1127,1129),[27]⟩,
  ⟨(1131,1166),[42]⟩,
  ⟨(1403,1424),[3]⟩,
  ⟨(1413,1414),[7]⟩,
  ⟨(1656,1695),[26]⟩,
  ⟨(1664,1752),[29]⟩,
  ⟨(1666,1743),[1]⟩,
  ⟨(1685,1686),[14]⟩,
  ⟨(1702,1743),[41]⟩,
  ⟨(1926,1985),[8]⟩,
  ⟨(1926,1990),[17]⟩,
  ⟨(1930,2070),[47]⟩,
  ⟨(1932,2032),[21]⟩,
  ⟨(1935,2060),[32]⟩,
  ⟨(1935,2089),[33]⟩,
  ⟨(1937,2022),[4]⟩,
  ⟨(1937,2051),[5]⟩,
  ⟨(1949,2032),[31]⟩,
  ⟨(1954,1976),[18]⟩,
  ⟨(1955,1985),[9]⟩,
  ⟨(1956,1974),[22]⟩,
  ⟨(1956,2003),[23]⟩,
  ⟨(1961,1993),[6]⟩,
  ⟨(1964,1997),[36]⟩,
  ⟨(1964,2002),[43]⟩,
  ⟨(1971,1983),[10]⟩,
  ⟨(1973,2022),[35]⟩,
  ⟨(1976,1983),[19]⟩,
  ⟨(1993,1997),[37]⟩,
  ⟨(2230,2339),[30]⟩,
  ⟨(2237,2272),[15, 25]⟩,
  ⟨(2256,2263),[12]⟩,
  ⟨(2268,2272),[40]⟩,
  ⟨(2488,2639),[50]⟩,
  ⟨(2490,2601),[24]⟩,
  ⟨(2495,2548),[20]⟩,
  ⟨(2502,2582),[48]⟩,
  ⟨(2502,2611),[49]⟩,
  ⟨(2507,2601),[34]⟩,
  ⟨(2531,2591),[38]⟩,
  ⟨(2533,2560),[46]⟩,
  ⟨(2536,2562),[44]⟩,
  ⟨(2536,2591),[45]⟩,
  ⟨(2792,2822),[11]⟩,
  ⟨(2801,2868),[51]⟩,
  ⟨(2803,2859),[16]⟩,
  ⟨(2808,2849),[13]⟩,
  ⟨(2810,2888),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1022
