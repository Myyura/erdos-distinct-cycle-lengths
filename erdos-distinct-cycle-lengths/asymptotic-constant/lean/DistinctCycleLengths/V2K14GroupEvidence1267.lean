module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1267
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (280, 281), (265, 264), (280, 281), (280, 281), (280, 281), (292, 293), (280, 281), (280, 281), (262, 262), (280, 281), (280, 281), (280, 281), (280, 281), (288, 289)]
def word : Nat → Nat := fun i => (masks0_125[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1113),[27]⟩,
  ⟨(1117,1119),[6]⟩,
  ⟨(1120,1124),[3]⟩,
  ⟨(1129,1130),[12]⟩,
  ⟨(1132,1136),[1]⟩,
  ⟨(1406,1409),[26]⟩,
  ⟨(1408,1413),[25]⟩,
  ⟨(1665,1669),[8]⟩,
  ⟨(1670,1675),[31]⟩,
  ⟨(1682,1687),[29]⟩,
  ⟨(1689,1692),[15]⟩,
  ⟨(1716,1721),[18]⟩,
  ⟨(1927,1931),[40, 42]⟩,
  ⟨(1942,1948),[47, 51]⟩,
  ⟨(1951,1954),[35]⟩,
  ⟨(1953,1958),[16]⟩,
  ⟨(1954,1960),[46, 49]⟩,
  ⟨(1963,1966),[34]⟩,
  ⟨(1965,1970),[17]⟩,
  ⟨(1966,1971),[30]⟩,
  ⟨(1968,1975),[21]⟩,
  ⟨(1977,1981),[9, 11]⟩,
  ⟨(1978,1983),[28]⟩,
  ⟨(1980,1987),[23]⟩,
  ⟨(1992,1998),[0, 4]⟩,
  ⟨(2004,2010),[2, 5]⟩,
  ⟨(2215,2220),[36]⟩,
  ⟨(2239,2243),[43]⟩,
  ⟨(2242,2249),[33]⟩,
  ⟨(2264,2271),[20]⟩,
  ⟨(2276,2283),[22]⟩,
  ⟨(2499,2505),[41, 44]⟩,
  ⟨(2511,2516),[38]⟩,
  ⟨(2513,2520),[13]⟩,
  ⟨(2523,2528),[37]⟩,
  ⟨(2525,2532),[14]⟩,
  ⟨(2538,2545),[32]⟩,
  ⟨(2540,2549),[19]⟩,
  ⟨(2549,2555),[7, 10]⟩,
  ⟨(2775,2782),[39]⟩,
  ⟨(2811,2817),[45]⟩,
  ⟨(2814,2822),[48]⟩,
  ⟨(2824,2833),[24]⟩,
  ⟨(2826,2834),[50]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1267
