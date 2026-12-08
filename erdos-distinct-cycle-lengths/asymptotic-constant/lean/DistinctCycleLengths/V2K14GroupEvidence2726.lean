module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2726
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(288, 290), (289, 290), (288, 289), (289, 290), (289, 290), (289, 290), (289, 290), (289, 290), (289, 290), (283, 286), (289, 290), (283, 286), (289, 290), (289, 290), (290, 291), (289, 290), (289, 290), (289, 290), (289, 290), (289, 290), (289, 290)]
def word : Nat → Nat := fun i => (masks1_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1155,1159),[22]⟩,
  ⟨(1156,1160),[13, 14]⟩,
  ⟨(1439,1446),[0, 26, 98]⟩,
  ⟨(1440,1447),[59]⟩,
  ⟨(1443,1449),[91]⟩,
  ⟨(1445,1451),[43]⟩,
  ⟨(2016,2025),[3, 23]⟩,
  ⟨(2017,2026),[12, 32, 97, 110]⟩,
  ⟨(2018,2027),[45, 69]⟩,
  ⟨(2021,2029),[103]⟩,
  ⟨(2022,2030),[71, 115]⟩,
  ⟨(2023,2031),[57]⟩,
  ⟨(2299,2311),[4, 8]⟩,
  ⟨(2300,2312),[27, 31]⟩,
  ⟨(2301,2313),[144, 146, 154, 158]⟩,
  ⟨(2304,2315),[7, 19, 119]⟩,
  ⟨(2305,2316),[1, 15, 72, 94]⟩,
  ⟨(2306,2317),[44]⟩,
  ⟨(2312,2320),[118, 124, 139, 151]⟩,
  ⟨(2313,2321),[60, 68, 161, 169]⟩,
  ⟨(2588,2602),[48, 52, 95, 99]⟩,
  ⟨(2594,2605),[9, 35, 92]⟩,
  ⟨(2595,2606),[64, 109, 117]⟩,
  ⟨(2596,2607),[55, 86, 143, 153, 162, 170]⟩,
  ⟨(2599,2609),[25, 33, 37, 41]⟩,
  ⟨(2600,2610),[2, 10, 16, 20, 81, 127]⟩,
  ⟨(2878,2892),[96]⟩,
  ⟨(2879,2893),[87]⟩,
  ⟨(2882,2895),[6, 18, 24, 36, 123, 131]⟩,
  ⟨(2883,2896),[11, 21, 29, 39, 47, 80, 82, 100, 106, 116, 141]⟩,
  ⟨(2884,2897),[56, 58, 156]⟩,
  ⟨(2889,2899),[93, 101]⟩,
  ⟨(2890,2900),[83, 89, 130, 136]⟩,
  ⟨(2891,2901),[46, 54]⟩,
  ⟨(3165,3181),[120, 122]⟩,
  ⟨(3166,3182),[62, 66, 107, 111]⟩,
  ⟨(3167,3183),[74, 78]⟩,
  ⟨(3172,3185),[102, 104]⟩,
  ⟨(3173,3186),[50, 63, 125, 129, 140, 152, 164, 172]⟩,
  ⟨(3174,3187),[76, 85, 147, 159, 168, 178]⟩,
  ⟨(3455,3471),[121]⟩,
  ⟨(3456,3472),[65, 108]⟩,
  ⟨(3457,3473),[77]⟩,
  ⟨(3460,3475),[34, 42, 135]⟩,
  ⟨(3461,3476),[28, 38, 53, 61, 90, 112, 126, 128, 149, 174]⟩,
  ⟨(3462,3477),[70, 155, 163]⟩,
  ⟨(3467,3479),[105, 113]⟩,
  ⟨(3468,3480),[73, 79]⟩,
  ⟨(3743,3761),[5, 17, 132, 134]⟩,
  ⟨(3744,3762),[30, 40, 165, 175]⟩,
  ⟨(3745,3763),[84, 88, 145, 157]⟩,
  ⟨(3750,3765),[114]⟩,
  ⟨(3751,3766),[49, 137, 150, 160, 166, 176]⟩,
  ⟨(3752,3767),[75]⟩,
  ⟨(3756,3770),[142, 148]⟩,
  ⟨(3757,3771),[171, 177]⟩,
  ⟨(4033,4051),[133]⟩,
  ⟨(4034,4052),[51]⟩,
  ⟨(4039,4056),[67, 138, 173]⟩,
  ⟨(4040,4057),[167]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7ffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 179 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7ffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 179 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2726
