module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R878
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(268, 269), (317, 317), (293, 293), (268, 269), (293, 293), (274, 274), (290, 290), (293, 293), (293, 293), (268, 269), (268, 269), (268, 269), (268, 269), (268, 269), (339, 341)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1122,1124),[3, 12, 28]⟩,
  ⟨(1168,1169),[6]⟩,
  ⟨(1196,1198),[0]⟩,
  ⟨(1395,1398),[26]⟩,
  ⟨(1411,1417),[25]⟩,
  ⟨(1658,1662),[15, 32]⟩,
  ⟨(1704,1707),[18]⟩,
  ⟨(1732,1736),[29]⟩,
  ⟨(1784,1787),[7]⟩,
  ⟨(1929,1933),[24, 34, 46, 49]⟩,
  ⟨(1981,1984),[1, 4, 16, 30, 40, 42]⟩,
  ⟨(1997,2003),[9, 11, 21, 35, 47, 50]⟩,
  ⟨(2043,2048),[2, 5, 17, 27]⟩,
  ⟨(2194,2200),[44]⟩,
  ⟨(2240,2245),[22]⟩,
  ⟨(2268,2274),[33]⟩,
  ⟨(2320,2325),[19, 36]⟩,
  ⟨(2515,2519),[8, 10, 20, 37]⟩,
  ⟨(2567,2570),[13]⟩,
  ⟨(2583,2589),[38]⟩,
  ⟨(2629,2634),[14, 31, 41, 43]⟩,
  ⟨(2776,2783),[51]⟩,
  ⟨(2804,2812),[45]⟩,
  ⟨(2856,2863),[23, 39, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R878
