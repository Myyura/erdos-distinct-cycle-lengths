module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1611
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 281), (297, 289), (285, 285), (271, 267), (285, 282), (281, 281), (266, 267), (280, 279), (303, 299), (287, 288), (263, 263), (293, 291), (292, 292), (289, 288), (270, 270)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1113),[48]⟩,
  ⟨(1125,1131),[3]⟩,
  ⟨(1129,1131),[11]⟩,
  ⟨(1131,1136),[16]⟩,
  ⟨(1140,1154),[1]⟩,
  ⟨(1392,1399),[0]⟩,
  ⟨(1415,1426),[26]⟩,
  ⟨(1658,1659),[45]⟩,
  ⟨(1670,1678),[7]⟩,
  ⟨(1695,1712),[14]⟩,
  ⟨(1703,1719),[5]⟩,
  ⟨(1717,1723),[36]⟩,
  ⟨(1940,1950),[19]⟩,
  ⟨(1947,1954),[6]⟩,
  ⟨(1947,1955),[15]⟩,
  ⟨(1947,1960),[4]⟩,
  ⟨(1948,1956),[42]⟩,
  ⟨(1948,1962),[40]⟩,
  ⟨(1951,1965),[22]⟩,
  ⟨(1954,1959),[2]⟩,
  ⟨(1958,1969),[10]⟩,
  ⟨(1958,1975),[8]⟩,
  ⟨(1961,1973),[17]⟩,
  ⟨(1964,1972),[47]⟩,
  ⟨(1977,1985),[44]⟩,
  ⟨(1986,1997),[37]⟩,
  ⟨(1987,1998),[12]⟩,
  ⟨(1991,2010),[27]⟩,
  ⟨(1993,2002),[33]⟩,
  ⟨(2006,2015),[29]⟩,
  ⟨(2007,2020),[35]⟩,
  ⟨(2020,2033),[31]⟩,
  ⟨(2200,2205),[41]⟩,
  ⟨(2248,2266),[9]⟩,
  ⟨(2258,2277),[18]⟩,
  ⟨(2264,2268),[32]⟩,
  ⟨(2281,2299),[34]⟩,
  ⟨(2516,2534),[20]⟩,
  ⟨(2519,2527),[51]⟩,
  ⟨(2519,2533),[50]⟩,
  ⟨(2526,2532),[49]⟩,
  ⟨(2527,2549),[23]⟩,
  ⟨(2539,2545),[46]⟩,
  ⟨(2542,2554),[24]⟩,
  ⟨(2549,2558),[13]⟩,
  ⟨(2556,2572),[25]⟩,
  ⟨(2562,2581),[39]⟩,
  ⟨(2778,2793),[43]⟩,
  ⟨(2803,2824),[21]⟩,
  ⟨(2805,2815),[28]⟩,
  ⟨(2828,2844),[30]⟩,
  ⟨(2844,2864),[38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1611
