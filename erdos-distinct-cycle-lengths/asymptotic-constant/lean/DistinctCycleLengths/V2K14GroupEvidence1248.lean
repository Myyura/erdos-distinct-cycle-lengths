module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1248
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(260, 281), (278, 278), (305, 289), (287, 287), (304, 281), (268, 281), (280, 281), (280, 281), (292, 305), (256, 257), (281, 292), (352, 353), (256, 257), (280, 281), (280, 286)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1114),[3]⟩,
  ⟨(1121,1122),[1]⟩,
  ⟨(1121,1159),[16]⟩,
  ⟨(1168,1172),[11]⟩,
  ⟨(1169,1188),[48]⟩,
  ⟨(1411,1415),[0]⟩,
  ⟨(1411,1419),[26]⟩,
  ⟨(1633,1654),[45]⟩,
  ⟨(1673,1710),[5]⟩,
  ⟨(1683,1718),[14]⟩,
  ⟨(1728,1763),[36]⟩,
  ⟨(1764,1772),[7]⟩,
  ⟨(1909,1951),[4]⟩,
  ⟨(1910,1957),[40]⟩,
  ⟨(1924,1935),[44]⟩,
  ⟨(1933,1970),[27]⟩,
  ⟨(1947,1948),[31]⟩,
  ⟨(1951,1953),[29]⟩,
  ⟨(1954,1955),[6]⟩,
  ⟨(1956,1960),[42]⟩,
  ⟨(1977,1980),[2]⟩,
  ⟨(1980,1989),[19]⟩,
  ⟨(1996,2012),[17]⟩,
  ⟨(2002,2015),[15]⟩,
  ⟨(2005,2047),[8]⟩,
  ⟨(2019,2025),[12]⟩,
  ⟨(2020,2031),[47]⟩,
  ⟨(2021,2027),[37]⟩,
  ⟨(2043,2044),[35]⟩,
  ⟨(2047,2049),[33]⟩,
  ⟨(2050,2051),[10]⟩,
  ⟨(2076,2085),[22]⟩,
  ⟨(2192,2229),[32]⟩,
  ⟨(2229,2254),[41]⟩,
  ⟨(2270,2271),[18]⟩,
  ⟨(2290,2322),[34]⟩,
  ⟨(2331,2366),[9]⟩,
  ⟨(2490,2500),[46]⟩,
  ⟨(2494,2548),[20]⟩,
  ⟨(2518,2567),[50]⟩,
  ⟨(2541,2580),[39]⟩,
  ⟨(2564,2570),[51]⟩,
  ⟨(2585,2590),[13]⟩,
  ⟨(2586,2596),[49]⟩,
  ⟨(2590,2644),[23]⟩,
  ⟨(2604,2622),[25]⟩,
  ⟨(2610,2625),[24]⟩,
  ⟨(2754,2788),[30]⟩,
  ⟨(2788,2829),[28]⟩,
  ⟨(2813,2831),[43]⟩,
  ⟨(2874,2878),[38]⟩,
  ⟨(2927,2928),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1248
