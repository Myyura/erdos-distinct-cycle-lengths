module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R935
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 142), (140, 141), (140, 141), (140, 141), (140, 141), (142, 142), (140, 141), (142, 142), (140, 141), (140, 141), (140, 141), (140, 141), (140, 141), (142, 142), (142, 142)]
def word : Nat → Nat := fun i => (masks0_142[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1130),[7, 46]⟩,
  ⟨(1128,1132),[0, 2, 35]⟩,
  ⟨(1404,1412),[3, 14]⟩,
  ⟨(1684,1694),[8, 45]⟩,
  ⟨(1688,1696),[1]⟩,
  ⟨(1692,1698),[27, 28]⟩,
  ⟨(1964,1976),[36, 47]⟩,
  ⟨(1968,1978),[10, 11, 12, 21, 22, 23, 31, 32, 33, 40, 41, 42]⟩,
  ⟨(1972,1980),[4, 5, 6, 15, 16, 17]⟩,
  ⟨(2244,2258),[9, 44]⟩,
  ⟨(2252,2262),[26, 29]⟩,
  ⟨(2256,2264),[19]⟩,
  ⟨(2532,2544),[37, 38, 39, 48, 49, 50]⟩,
  ⟨(2536,2546),[13, 24, 34, 43]⟩,
  ⟨(2800,2820),[51]⟩,
  ⟨(2812,2826),[25, 30]⟩,
  ⟨(2816,2828),[18, 20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R935
