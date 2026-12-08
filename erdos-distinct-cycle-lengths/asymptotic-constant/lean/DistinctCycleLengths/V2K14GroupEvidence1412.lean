module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1412
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 269), (264, 266), (289, 291), (264, 266), (289, 291), (344, 339), (289, 291), (289, 291), (295, 295), (264, 266), (308, 304), (264, 266), (264, 266), (297, 299), (264, 266)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1106,1114),[3, 6]⟩,
  ⟨(1145,1151),[28]⟩,
  ⟨(1151,1155),[12]⟩,
  ⟨(1191,1192),[0]⟩,
  ⟨(1397,1401),[25]⟩,
  ⟨(1401,1406),[26]⟩,
  ⟨(1673,1683),[32]⟩,
  ⟨(1679,1687),[15, 18]⟩,
  ⟨(1720,1723),[7]⟩,
  ⟨(1747,1752),[29]⟩,
  ⟨(1905,1919),[27, 35]⟩,
  ⟨(1932,1948),[2, 5, 9, 11]⟩,
  ⟨(1948,1954),[47, 50]⟩,
  ⟨(1975,1983),[17, 21]⟩,
  ⟨(1979,1988),[30, 34]⟩,
  ⟨(2018,2025),[1, 4]⟩,
  ⟨(2022,2023),[40, 42, 46, 49]⟩,
  ⟨(2060,2061),[16, 24]⟩,
  ⟨(2207,2219),[22]⟩,
  ⟨(2246,2256),[44]⟩,
  ⟨(2275,2284),[33, 36]⟩,
  ⟨(2293,2296),[19]⟩,
  ⟨(2483,2501),[31, 38]⟩,
  ⟨(2526,2536),[41, 43]⟩,
  ⟨(2553,2565),[14]⟩,
  ⟨(2557,2570),[37]⟩,
  ⟨(2596,2607),[8, 10]⟩,
  ⟨(2639,2642),[13, 20]⟩,
  ⟨(2774,2788),[51]⟩,
  ⟨(2803,2816),[39]⟩,
  ⟨(2821,2828),[23]⟩,
  ⟨(2848,2857),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1412
