module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1727
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(151, 148), (151, 148), (119, 122), (154, 152), (144, 144), (154, 152), (142, 144), (142, 144), (154, 152), (113, 112), (113, 112), (136, 136), (142, 144), (154, 152), (144, 144), (144, 144), (142, 144), (142, 144), (142, 144), (136, 136), (136, 136)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1120),[1, 13, 15]⟩,
  ⟨(1168,1180),[43]⟩,
  ⟨(1184,1192),[28, 146]⟩,
  ⟨(1632,1636),[90]⟩,
  ⟨(1642,1644),[6, 14]⟩,
  ⟨(1680,1696),[11, 17, 27]⟩,
  ⟨(1704,1728),[25]⟩,
  ⟨(1776,1796),[65, 109]⟩,
  ⟨(1792,1808),[131]⟩,
  ⟨(1808,1836),[87]⟩,
  ⟨(2176,2180),[96, 102, 106]⟩,
  ⟨(2186,2188),[0, 2, 4, 5, 8, 16]⟩,
  ⟨(2204,2208),[105]⟩,
  ⟨(2208,2212),[46, 68, 112]⟩,
  ⟨(2210,2220),[10, 18]⟩,
  ⟨(2218,2220),[36, 49, 55, 77, 115, 150]⟩,
  ⟨(2224,2240),[3]⟩,
  ⟨(2252,2258),[93, 99]⟩,
  ⟨(2748,2752),[94, 104]⟩,
  ⟨(2752,2756),[52, 58, 62, 74, 80, 84, 118, 124, 128]⟩,
  ⟨(2754,2764),[12, 20, 24, 26]⟩,
  ⟨(2762,2764),[29, 30, 37, 44, 45, 47, 48, 51, 56, 66, 67, 78, 113, 114, 117, 148, 149, 152]⟩,
  ⟨(2768,2784),[9, 19, 23]⟩,
  ⟨(2780,2784),[61, 83, 127]⟩,
  ⟨(2786,2796),[34, 53, 57, 75, 123, 154]⟩,
  ⟨(2796,2802),[88, 89, 91, 92, 95, 100]⟩,
  ⟨(2800,2808),[22]⟩,
  ⟨(2800,2816),[31, 147]⟩,
  ⟨(2826,2828),[97, 101]⟩,
  ⟨(2828,2834),[71, 121, 136, 140]⟩,
  ⟨(3324,3328),[50, 60, 72, 82, 116, 126]⟩,
  ⟨(3330,3340),[35, 42, 54, 59, 63, 64, 76, 86, 125, 129, 156, 160]⟩,
  ⟨(3344,3352),[7, 21]⟩,
  ⟨(3344,3360),[33, 38, 41, 153, 155, 159]⟩,
  ⟨(3370,3372),[98, 103, 107, 108]⟩,
  ⟨(3372,3378),[69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141]⟩,
  ⟨(3376,3384),[40, 158]⟩,
  ⟨(3402,3404),[79, 119, 138, 142]⟩,
  ⟨(3920,3928),[32, 39, 151, 157]⟩,
  ⟨(3946,3948),[81, 85, 120, 130, 139, 143, 144, 145]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 161 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 161 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1727
