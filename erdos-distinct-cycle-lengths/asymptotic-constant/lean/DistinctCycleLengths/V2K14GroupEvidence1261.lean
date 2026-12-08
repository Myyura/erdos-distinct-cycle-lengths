module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1261
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 290), (281, 254), (277, 297), (262, 302), (269, 265), (293, 289), (336, 330), (292, 273), (268, 265), (281, 320), (264, 261), (327, 318), (276, 283), (267, 252), (349, 309)]
def word : Nat → Nat := fun i => (masks0_153[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1123,1127),[3]⟩,
  ⟨(1139,1164),[6]⟩,
  ⟨(1142,1161),[43]⟩,
  ⟨(1149,1172),[0]⟩,
  ⟨(1161,1198),[31]⟩,
  ⟨(1406,1444),[22]⟩,
  ⟨(1418,1434),[1]⟩,
  ⟨(1635,1673),[42]⟩,
  ⟨(1700,1760),[21]⟩,
  ⟨(1704,1779),[10]⟩,
  ⟨(1709,1787),[7]⟩,
  ⟨(1736,1755),[28]⟩,
  ⟨(1907,1972),[32]⟩,
  ⟨(1908,1971),[18]⟩,
  ⟨(1928,1935),[29]⟩,
  ⟨(1929,1934),[14]⟩,
  ⟨(1933,1993),[15]⟩,
  ⟨(1951,1985),[25]⟩,
  ⟨(1963,1991),[4]⟩,
  ⟨(1967,2011),[36]⟩,
  ⟨(1970,1972),[19]⟩,
  ⟨(1981,2073),[40]⟩,
  ⟨(2009,2032),[23]⟩,
  ⟨(2018,2019),[8]⟩,
  ⟨(2026,2077),[37]⟩,
  ⟨(2030,2039),[12]⟩,
  ⟨(2033,2129),[9]⟩,
  ⟨(2045,2072),[41]⟩,
  ⟨(2052,2053),[2]⟩,
  ⟨(2053,2058),[46]⟩,
  ⟨(2054,2140),[13]⟩,
  ⟨(2069,2074),[49]⟩,
  ⟨(2231,2234),[20]⟩,
  ⟨(2233,2250),[48]⟩,
  ⟨(2257,2335),[17]⟩,
  ⟨(2313,2411),[34]⟩,
  ⟨(2324,2352),[11]⟩,
  ⟨(2508,2556),[38]⟩,
  ⟨(2541,2591),[33]⟩,
  ⟨(2554,2562),[30]⟩,
  ⟨(2554,2573),[26]⟩,
  ⟨(2554,2602),[44]⟩,
  ⟨(2571,2618),[39]⟩,
  ⟨(2582,2625),[5]⟩,
  ⟨(2601,2618),[45]⟩,
  ⟨(2646,2656),[47]⟩,
  ⟨(2657,2677),[50]⟩,
  ⟨(2788,2809),[16]⟩,
  ⟨(2791,2849),[27]⟩,
  ⟨(2815,2848),[51]⟩,
  ⟨(2912,2913),[24]⟩,
  ⟨(2956,2961),[35]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1261
