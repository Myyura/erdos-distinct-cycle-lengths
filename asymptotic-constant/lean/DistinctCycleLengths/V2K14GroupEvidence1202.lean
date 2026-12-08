module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1202
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 286), (280, 282), (280, 282), (280, 282), (280, 282), (277, 280), (280, 282), (285, 282), (280, 282), (289, 286), (289, 286), (280, 282), (280, 282), (301, 298), (289, 286)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1134,1140),[42]⟩,
  ⟨(1136,1138),[0, 28]⟩,
  ⟨(1148,1150),[2, 27]⟩,
  ⟨(1397,1408),[3]⟩,
  ⟨(1405,1410),[7]⟩,
  ⟨(1698,1700),[14, 26, 29]⟩,
  ⟨(1710,1712),[1, 41]⟩,
  ⟨(1975,1980),[4, 21, 22, 31, 32, 47]⟩,
  ⟨(1982,1983),[8, 17, 18, 35, 36, 43]⟩,
  ⟨(1987,1992),[5, 6, 23, 33]⟩,
  ⟨(1994,1995),[9, 10, 19, 37]⟩,
  ⟨(2258,2264),[25]⟩,
  ⟨(2260,2262),[15, 40]⟩,
  ⟨(2270,2276),[30]⟩,
  ⟨(2272,2274),[12]⟩,
  ⟨(2552,2553),[48]⟩,
  ⟨(2554,2561),[44]⟩,
  ⟨(2564,2565),[24, 34, 49, 50]⟩,
  ⟨(2566,2573),[20, 38, 45, 46]⟩,
  ⟨(2818,2828),[51]⟩,
  ⟨(2820,2826),[11, 39]⟩,
  ⟨(2832,2838),[13, 16]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1202
