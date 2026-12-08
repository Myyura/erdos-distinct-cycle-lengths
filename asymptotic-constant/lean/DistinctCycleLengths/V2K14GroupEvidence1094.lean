module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1094
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 285), (284, 291), (289, 286), (284, 281), (285, 280), (284, 291), (274, 271), (284, 281), (279, 286), (290, 285), (290, 275), (274, 277), (279, 282), (314, 285), (290, 285)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1142),[28]⟩,
  ⟨(1110,1136),[0]⟩,
  ⟨(1119,1157),[27]⟩,
  ⟨(1127,1157),[2]⟩,
  ⟨(1132,1148),[42]⟩,
  ⟨(1405,1416),[7]⟩,
  ⟨(1410,1411),[3]⟩,
  ⟨(1672,1704),[14]⟩,
  ⟨(1676,1686),[26]⟩,
  ⟨(1687,1693),[1]⟩,
  ⟨(1701,1725),[41]⟩,
  ⟨(1708,1722),[29]⟩,
  ⟨(1937,1980),[8]⟩,
  ⟨(1941,1956),[21]⟩,
  ⟨(1941,1976),[35]⟩,
  ⟨(1947,1990),[17, 31]⟩,
  ⟨(1950,1981),[22]⟩,
  ⟨(1951,1986),[4]⟩,
  ⟨(1965,2010),[6, 23]⟩,
  ⟨(1966,1985),[47]⟩,
  ⟨(1966,1995),[9]⟩,
  ⟨(1970,1971),[5]⟩,
  ⟨(1970,1981),[36]⟩,
  ⟨(1980,1991),[43]⟩,
  ⟨(1981,2014),[19, 33]⟩,
  ⟨(1985,2010),[37]⟩,
  ⟨(1995,1996),[18, 32]⟩,
  ⟨(2001,2014),[10]⟩,
  ⟨(2216,2242),[25]⟩,
  ⟨(2249,2273),[12]⟩,
  ⟨(2254,2258),[40]⟩,
  ⟨(2265,2299),[30]⟩,
  ⟨(2270,2290),[15]⟩,
  ⟨(2517,2530),[48]⟩,
  ⟨(2531,2556),[44]⟩,
  ⟨(2535,2590),[46]⟩,
  ⟨(2541,2550),[24, 45]⟩,
  ⟨(2545,2546),[20, 34, 49]⟩,
  ⟨(2550,2561),[38]⟩,
  ⟨(2551,2594),[50]⟩,
  ⟨(2778,2830),[11]⟩,
  ⟨(2784,2824),[39]⟩,
  ⟨(2814,2828),[51]⟩,
  ⟨(2827,2867),[16]⟩,
  ⟨(2839,2867),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1094
