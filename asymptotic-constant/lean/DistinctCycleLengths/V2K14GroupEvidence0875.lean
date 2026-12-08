module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R875
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 269), (269, 266), (294, 291), (269, 266), (294, 291), (349, 340), (294, 291), (294, 291), (300, 295), (269, 266), (312, 304), (269, 266), (269, 266), (302, 299), (269, 266)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1126),[3, 6]⟩,
  ⟨(1151,1165),[28]⟩,
  ⟨(1155,1170),[12]⟩,
  ⟨(1192,1212),[0]⟩,
  ⟨(1401,1421),[25]⟩,
  ⟨(1407,1426),[26]⟩,
  ⟨(1683,1703),[32]⟩,
  ⟨(1687,1708),[15, 18]⟩,
  ⟨(1724,1750),[7]⟩,
  ⟨(1753,1777),[29]⟩,
  ⟨(1919,1940),[27, 35]⟩,
  ⟨(1948,1967),[2, 5, 9, 11]⟩,
  ⟨(1954,1982),[47, 50]⟩,
  ⟨(1983,2009),[17, 21]⟩,
  ⟨(1989,2014),[30, 34]⟩,
  ⟨(2024,2056),[40, 42, 46, 49]⟩,
  ⟨(2026,2053),[1, 4]⟩,
  ⟨(2061,2095),[16, 24]⟩,
  ⟨(2219,2246),[22]⟩,
  ⟨(2256,2285),[44]⟩,
  ⟨(2285,2315),[33, 36]⟩,
  ⟨(2297,2332),[19]⟩,
  ⟨(2501,2528),[31, 38]⟩,
  ⟨(2536,2570),[41, 43]⟩,
  ⟨(2565,2597),[14]⟩,
  ⟨(2571,2602),[37]⟩,
  ⟨(2608,2641),[8, 10]⟩,
  ⟨(2643,2683),[13, 20]⟩,
  ⟨(2788,2823),[51]⟩,
  ⟨(2817,2853),[39]⟩,
  ⟨(2829,2870),[23]⟩,
  ⟨(2858,2897),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R875
