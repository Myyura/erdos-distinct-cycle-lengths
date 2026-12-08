module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R740
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 269), (265, 267), (289, 291), (265, 267), (289, 291), (342, 339), (289, 291), (289, 291), (295, 295), (265, 267), (306, 303), (265, 267), (265, 267), (297, 298), (265, 267)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1116),[3, 6]⟩,
  ⟨(1146,1151),[28]⟩,
  ⟨(1151,1154),[12]⟩,
  ⟨(1191,1192),[0]⟩,
  ⟨(1398,1402),[25]⟩,
  ⟨(1404,1409),[26]⟩,
  ⟨(1676,1685),[32]⟩,
  ⟨(1681,1688),[15, 18]⟩,
  ⟨(1721,1726),[7]⟩,
  ⟨(1747,1753),[29]⟩,
  ⟨(1911,1923),[27, 35]⟩,
  ⟨(1937,1950),[2, 5, 9, 11]⟩,
  ⟨(1950,1957),[47, 50]⟩,
  ⟨(1976,1984),[17, 21]⟩,
  ⟨(1982,1991),[30, 34]⟩,
  ⟨(2020,2026),[1, 4]⟩,
  ⟨(2021,2025),[40, 42, 46, 49]⟩,
  ⟨(2059,2060),[16, 24]⟩,
  ⟨(2211,2222),[22]⟩,
  ⟨(2249,2257),[44]⟩,
  ⟨(2277,2287),[33, 36]⟩,
  ⟨(2294,2298),[19]⟩,
  ⟨(2489,2505),[31, 38]⟩,
  ⟨(2528,2539),[41, 43]⟩,
  ⟨(2554,2566),[14]⟩,
  ⟨(2560,2573),[37]⟩,
  ⟨(2598,2608),[8, 10]⟩,
  ⟨(2637,2642),[13, 20]⟩,
  ⟨(2779,2791),[51]⟩,
  ⟨(2807,2821),[39]⟩,
  ⟨(2824,2832),[23]⟩,
  ⟨(2850,2859),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R740
