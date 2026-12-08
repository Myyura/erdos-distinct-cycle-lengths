module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1271
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 305), (280, 281), (267, 266), (280, 281), (280, 281), (280, 281), (292, 293), (280, 281), (280, 281), (263, 263), (280, 281), (280, 281), (280, 281), (280, 281), (288, 289)]
def word : Nat → Nat := fun i => (masks0_125[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1111,1114),[27]⟩,
  ⟨(1119,1121),[6]⟩,
  ⟨(1120,1124),[3]⟩,
  ⟨(1131,1133),[12]⟩,
  ⟨(1132,1136),[1]⟩,
  ⟨(1407,1411),[26]⟩,
  ⟨(1408,1413),[25]⟩,
  ⟨(1667,1671),[8]⟩,
  ⟨(1671,1676),[31]⟩,
  ⟨(1683,1688),[29]⟩,
  ⟨(1691,1695),[15]⟩,
  ⟨(1716,1722),[18]⟩,
  ⟨(1930,1934),[40, 42]⟩,
  ⟨(1943,1949),[47, 51]⟩,
  ⟨(1954,1958),[35]⟩,
  ⟨(1955,1960),[16]⟩,
  ⟨(1955,1961),[46, 49]⟩,
  ⟨(1966,1970),[34]⟩,
  ⟨(1967,1972),[17]⟩,
  ⟨(1967,1973),[30]⟩,
  ⟨(1968,1975),[21]⟩,
  ⟨(1979,1984),[9, 11]⟩,
  ⟨(1979,1985),[28]⟩,
  ⟨(1980,1987),[23]⟩,
  ⟨(1992,1999),[0, 4]⟩,
  ⟨(2004,2011),[2, 5]⟩,
  ⟨(2218,2223),[36]⟩,
  ⟨(2242,2247),[43]⟩,
  ⟨(2243,2250),[33]⟩,
  ⟨(2264,2272),[20]⟩,
  ⟨(2276,2284),[22]⟩,
  ⟨(2502,2508),[41, 44]⟩,
  ⟨(2514,2520),[38]⟩,
  ⟨(2515,2522),[13]⟩,
  ⟨(2526,2532),[37]⟩,
  ⟨(2527,2534),[14]⟩,
  ⟨(2539,2547),[32]⟩,
  ⟨(2540,2549),[19]⟩,
  ⟨(2551,2558),[7, 10]⟩,
  ⟨(2778,2785),[39]⟩,
  ⟨(2814,2821),[45]⟩,
  ⟨(2815,2824),[48]⟩,
  ⟨(2824,2834),[24]⟩,
  ⟨(2827,2836),[50]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1271
