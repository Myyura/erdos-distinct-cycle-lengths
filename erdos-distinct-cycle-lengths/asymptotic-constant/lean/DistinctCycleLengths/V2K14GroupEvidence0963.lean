module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R963
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 267), (289, 291), (267, 269), (342, 339), (289, 291), (306, 303), (289, 291), (295, 295), (289, 291), (265, 267), (297, 298), (265, 267), (265, 267), (265, 267), (265, 267)]
def word : Nat → Nat := fun i => (masks0_155[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1116),[2, 29]⟩,
  ⟨(1122,1127),[48]⟩,
  ⟨(1127,1130),[1]⟩,
  ⟨(1191,1192),[0]⟩,
  ⟨(1422,1426),[19]⟩,
  ⟨(1428,1433),[6]⟩,
  ⟨(1657,1664),[4]⟩,
  ⟨(1700,1709),[24]⟩,
  ⟨(1705,1712),[28]⟩,
  ⟨(1721,1726),[3]⟩,
  ⟨(1723,1729),[49]⟩,
  ⟨(1935,1947),[7, 11]⟩,
  ⟨(1937,1950),[17, 21, 41, 45]⟩,
  ⟨(1950,1957),[13, 37]⟩,
  ⟨(1952,1960),[47]⟩,
  ⟨(1958,1967),[34]⟩,
  ⟨(2000,2008),[15]⟩,
  ⟨(2006,2015),[10]⟩,
  ⟨(2020,2026),[16, 40]⟩,
  ⟨(2021,2025),[8, 12, 32, 36]⟩,
  ⟨(2083,2084),[14, 18]⟩,
  ⟨(2235,2246),[30]⟩,
  ⟨(2253,2263),[50]⟩,
  ⟨(2270,2274),[5]⟩,
  ⟨(2297,2305),[22]⟩,
  ⟨(2301,2311),[25]⟩,
  ⟨(2465,2481),[35, 39]⟩,
  ⟨(2528,2539),[9, 33]⟩,
  ⟨(2530,2542),[43]⟩,
  ⟨(2536,2549),[38]⟩,
  ⟨(2598,2608),[20, 44]⟩,
  ⟨(2613,2618),[42, 46]⟩,
  ⟨(2802,2811),[51]⟩,
  ⟨(2827,2839),[26]⟩,
  ⟨(2831,2845),[27]⟩,
  ⟨(2848,2856),[31]⟩,
  ⟨(2898,2907),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R963
