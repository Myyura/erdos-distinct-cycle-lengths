module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R955
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 277), (289, 284), (290, 285), (278, 274), (281, 277), (281, 277), (281, 277), (281, 277), (306, 301), (281, 277), (281, 277), (294, 289), (281, 277), (281, 277), (281, 277)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1113,1130),[3]⟩,
  ⟨(1115,1132),[1]⟩,
  ⟨(1120,1137),[11, 48]⟩,
  ⟨(1132,1149),[16]⟩,
  ⟨(1400,1422),[0]⟩,
  ⟨(1406,1427),[26]⟩,
  ⟨(1662,1686),[45]⟩,
  ⟨(1674,1700),[5]⟩,
  ⟨(1679,1705),[7]⟩,
  ⟨(1693,1719),[14]⟩,
  ⟨(1698,1724),[36]⟩,
  ⟨(1936,1964),[6, 42]⟩,
  ⟨(1943,1972),[4, 40]⟩,
  ⟨(1947,1976),[2]⟩,
  ⟨(1948,1977),[10]⟩,
  ⟨(1954,1984),[44]⟩,
  ⟨(1955,1985),[8]⟩,
  ⟨(1960,1989),[19]⟩,
  ⟨(1966,1997),[12, 47]⟩,
  ⟨(1967,1997),[27]⟩,
  ⟨(1971,2001),[15, 29]⟩,
  ⟨(1972,2002),[22, 37]⟩,
  ⟨(1978,2009),[17, 31]⟩,
  ⟨(1983,2014),[33]⟩,
  ⟨(1990,2022),[35]⟩,
  ⟨(2221,2254),[41]⟩,
  ⟨(2240,2273),[32]⟩,
  ⟨(2240,2275),[9]⟩,
  ⟨(2252,2287),[18]⟩,
  ⟨(2259,2294),[34]⟩,
  ⟨(2501,2538),[46]⟩,
  ⟨(2502,2539),[51]⟩,
  ⟨(2509,2547),[50]⟩,
  ⟨(2513,2551),[13, 49]⟩,
  ⟨(2521,2559),[20]⟩,
  ⟨(2533,2572),[23, 39]⟩,
  ⟨(2537,2576),[24]⟩,
  ⟨(2544,2584),[25]⟩,
  ⟨(2782,2824),[43]⟩,
  ⟨(2799,2841),[28]⟩,
  ⟨(2801,2843),[30]⟩,
  ⟨(2818,2862),[21, 38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R955
