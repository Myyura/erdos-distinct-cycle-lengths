module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R243
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(306, 306), (281, 282), (290, 289), (281, 282), (281, 282), (279, 278), (281, 282), (293, 294), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (289, 290)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1130,1132),[0]⟩,
  ⟨(1133,1135),[6]⟩,
  ⟨(1136,1140),[3, 28]⟩,
  ⟨(1158,1159),[12]⟩,
  ⟨(1413,1418),[25]⟩,
  ⟨(1428,1430),[26]⟩,
  ⟨(1686,1692),[32]⟩,
  ⟨(1701,1703),[7]⟩,
  ⟨(1704,1708),[29]⟩,
  ⟨(1711,1716),[18]⟩,
  ⟨(1732,1735),[15]⟩,
  ⟨(1965,1970),[24, 46]⟩,
  ⟨(1974,1977),[16, 40]⟩,
  ⟨(1975,1982),[47]⟩,
  ⟨(1977,1982),[49]⟩,
  ⟨(1984,1989),[17]⟩,
  ⟨(1986,1989),[42]⟩,
  ⟨(1987,1994),[21, 50]⟩,
  ⟨(1990,1994),[4]⟩,
  ⟨(1999,2001),[34]⟩,
  ⟨(2000,2006),[5, 27]⟩,
  ⟨(2002,2006),[1, 30]⟩,
  ⟨(2009,2013),[11, 35]⟩,
  ⟨(2012,2018),[2]⟩,
  ⟨(2021,2025),[9]⟩,
  ⟨(2254,2260),[33]⟩,
  ⟨(2275,2279),[36]⟩,
  ⟨(2279,2284),[19]⟩,
  ⟨(2282,2287),[44]⟩,
  ⟨(2285,2292),[22]⟩,
  ⟨(2539,2546),[20]⟩,
  ⟨(2546,2553),[41]⟩,
  ⟨(2548,2553),[13]⟩,
  ⟨(2558,2565),[14, 43]⟩,
  ⟨(2561,2565),[10]⟩,
  ⟨(2573,2577),[8, 37]⟩,
  ⟨(2574,2582),[31]⟩,
  ⟨(2583,2589),[38]⟩,
  ⟨(2825,2831),[39]⟩,
  ⟨(2835,2844),[51]⟩,
  ⟨(2850,2855),[45]⟩,
  ⟨(2853,2860),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R243
