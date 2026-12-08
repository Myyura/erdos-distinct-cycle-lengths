module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R240
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 306), (280, 281), (292, 291), (280, 281), (280, 281), (280, 279), (280, 281), (293, 293), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (289, 289)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1129,1130),[0]⟩,
  ⟨(1132,1134),[6]⟩,
  ⟨(1133,1136),[3, 28]⟩,
  ⟨(1157,1159),[12]⟩,
  ⟨(1409,1413),[25]⟩,
  ⟨(1425,1428),[26]⟩,
  ⟨(1680,1686),[32]⟩,
  ⟨(1701,1702),[7]⟩,
  ⟨(1702,1704),[29]⟩,
  ⟨(1705,1711),[18]⟩,
  ⟨(1730,1733),[15]⟩,
  ⟨(1960,1965),[24, 46]⟩,
  ⟨(1969,1975),[47]⟩,
  ⟨(1972,1975),[16, 40]⟩,
  ⟨(1973,1977),[49]⟩,
  ⟨(1981,1985),[17]⟩,
  ⟨(1982,1987),[21, 50]⟩,
  ⟨(1985,1987),[42]⟩,
  ⟨(1985,1990),[4]⟩,
  ⟨(1994,2000),[5, 27]⟩,
  ⟨(1997,2000),[34]⟩,
  ⟨(1998,2002),[1, 30]⟩,
  ⟨(2006,2010),[11, 35]⟩,
  ⟨(2007,2012),[2]⟩,
  ⟨(2019,2022),[9]⟩,
  ⟨(2249,2254),[33]⟩,
  ⟨(2274,2276),[36]⟩,
  ⟨(2274,2279),[19]⟩,
  ⟨(2277,2283),[44]⟩,
  ⟨(2278,2285),[22]⟩,
  ⟨(2533,2539),[20]⟩,
  ⟨(2541,2547),[41]⟩,
  ⟨(2545,2549),[13]⟩,
  ⟨(2554,2559),[14, 43]⟩,
  ⟨(2557,2562),[10]⟩,
  ⟨(2567,2574),[31]⟩,
  ⟨(2570,2574),[8, 37]⟩,
  ⟨(2579,2584),[38]⟩,
  ⟨(2821,2826),[39]⟩,
  ⟨(2825,2835),[51]⟩,
  ⟨(2846,2851),[45]⟩,
  ⟨(2847,2853),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R240
