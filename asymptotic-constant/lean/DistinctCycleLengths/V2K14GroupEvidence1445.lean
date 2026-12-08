module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1445
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 286), (288, 287), (283, 293), (272, 278), (281, 281), (274, 279), (280, 276), (273, 285), (304, 304), (281, 280), (282, 275), (291, 291), (277, 282), (279, 278), (281, 279)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1139),[3]⟩,
  ⟨(1120,1132),[1]⟩,
  ⟨(1121,1134),[11]⟩,
  ⟨(1125,1135),[48]⟩,
  ⟨(1136,1139),[16]⟩,
  ⟨(1406,1414),[0]⟩,
  ⟨(1411,1428),[26]⟩,
  ⟨(1671,1709),[7]⟩,
  ⟨(1674,1677),[45]⟩,
  ⟨(1680,1699),[5]⟩,
  ⟨(1701,1712),[14]⟩,
  ⟨(1710,1711),[36]⟩,
  ⟨(1942,1956),[42]⟩,
  ⟨(1942,1970),[40]⟩,
  ⟨(1944,1953),[6]⟩,
  ⟨(1944,1967),[4]⟩,
  ⟨(1950,1972),[2]⟩,
  ⟨(1951,1971),[10]⟩,
  ⟨(1951,1985),[8]⟩,
  ⟨(1958,1981),[44]⟩,
  ⟨(1967,1996),[12]⟩,
  ⟨(1969,1998),[27]⟩,
  ⟨(1971,2011),[29]⟩,
  ⟨(1975,1977),[19]⟩,
  ⟨(1979,1981),[47]⟩,
  ⟨(1983,1994),[15]⟩,
  ⟨(1984,1993),[22]⟩,
  ⟨(1985,2009),[31]⟩,
  ⟨(1986,1992),[37]⟩,
  ⟨(1992,1997),[17]⟩,
  ⟨(1992,2011),[33]⟩,
  ⟨(2006,2009),[35]⟩,
  ⟨(2224,2252),[41]⟩,
  ⟨(2247,2269),[9]⟩,
  ⟨(2249,2263),[32]⟩,
  ⟨(2261,2279),[18]⟩,
  ⟨(2272,2287),[34]⟩,
  ⟨(2502,2539),[46]⟩,
  ⟨(2511,2554),[13]⟩,
  ⟨(2517,2520),[51]⟩,
  ⟨(2517,2534),[50]⟩,
  ⟨(2523,2539),[49]⟩,
  ⟨(2535,2545),[20]⟩,
  ⟨(2542,2563),[23]⟩,
  ⟨(2544,2562),[39]⟩,
  ⟨(2544,2576),[24]⟩,
  ⟨(2558,2574),[25]⟩,
  ⟨(2799,2838),[28]⟩,
  ⟨(2800,2812),[43]⟩,
  ⟨(2811,2839),[30]⟩,
  ⟨(2828,2849),[21]⟩,
  ⟨(2832,2854),[38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1445
