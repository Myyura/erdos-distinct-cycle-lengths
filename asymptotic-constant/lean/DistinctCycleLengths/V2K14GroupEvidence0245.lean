module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R245
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 308), (282, 283), (288, 286), (282, 283), (282, 283), (278, 277), (282, 283), (294, 295), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (290, 291)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1132,1134),[0]⟩,
  ⟨(1134,1135),[6]⟩,
  ⟨(1140,1144),[3, 28]⟩,
  ⟨(1159,1160),[12]⟩,
  ⟨(1418,1423),[25]⟩,
  ⟨(1431,1434),[26]⟩,
  ⟨(1692,1698),[32]⟩,
  ⟨(1702,1703),[7]⟩,
  ⟨(1708,1712),[29]⟩,
  ⟨(1717,1723),[18]⟩,
  ⟨(1735,1738),[15]⟩,
  ⟨(1970,1975),[24, 46]⟩,
  ⟨(1976,1978),[16, 40]⟩,
  ⟨(1982,1987),[49]⟩,
  ⟨(1982,1989),[47]⟩,
  ⟨(1988,1990),[42]⟩,
  ⟨(1988,1992),[17]⟩,
  ⟨(1994,2001),[21, 50]⟩,
  ⟨(1995,2000),[4]⟩,
  ⟨(2001,2003),[34]⟩,
  ⟨(2007,2012),[1, 30]⟩,
  ⟨(2007,2014),[5, 27]⟩,
  ⟨(2013,2017),[11, 35]⟩,
  ⟨(2019,2026),[2]⟩,
  ⟨(2025,2029),[9]⟩,
  ⟨(2260,2266),[33]⟩,
  ⟨(2278,2281),[36]⟩,
  ⟨(2285,2291),[19]⟩,
  ⟨(2287,2292),[44]⟩,
  ⟨(2293,2301),[22]⟩,
  ⟨(2546,2553),[20]⟩,
  ⟨(2552,2556),[13]⟩,
  ⟨(2552,2558),[41]⟩,
  ⟨(2564,2570),[14, 43]⟩,
  ⟨(2565,2569),[10]⟩,
  ⟨(2577,2581),[8, 37]⟩,
  ⟨(2583,2592),[31]⟩,
  ⟨(2589,2595),[38]⟩,
  ⟨(2830,2835),[39]⟩,
  ⟨(2845,2855),[51]⟩,
  ⟨(2855,2860),[45]⟩,
  ⟨(2861,2869),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R245
