module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2880
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(322, 317), (298, 294), (298, 294), (298, 294), (298, 294), (298, 294), (298, 294), (298, 294), (274, 294), (298, 294), (298, 294), (298, 294), (250, 342), (298, 246), (298, 294), (346, 294), (298, 294), (298, 294), (274, 294), (298, 294), (298, 294)]
def word : Nat → Nat := fun i => (masks1_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1422,1514),[182]⟩,
  ⟨(1466,1493),[3]⟩,
  ⟨(1466,1518),[47]⟩,
  ⟨(1470,1490),[1, 7, 17, 64]⟩,
  ⟨(1716,1812),[134]⟩,
  ⟨(1740,1764),[120, 163]⟩,
  ⟨(1764,1812),[29]⟩,
  ⟨(1787,1812),[0, 14, 55]⟩,
  ⟨(2010,2110),[136]⟩,
  ⟨(2033,2134),[130]⟩,
  ⟨(2038,2058),[13, 18, 59, 105, 118, 156, 178]⟩,
  ⟨(2062,2081),[104]⟩,
  ⟨(2062,2106),[36]⟩,
  ⟨(2081,2110),[2, 8, 16, 63]⟩,
  ⟨(2086,2129),[32]⟩,
  ⟨(2288,2352),[172]⟩,
  ⟨(2304,2408),[139, 187, 193]⟩,
  ⟨(2327,2432),[183]⟩,
  ⟨(2336,2352),[6, 11, 25, 61]⟩,
  ⟨(2352,2384),[15, 24, 56, 66, 77]⟩,
  ⟨(2360,2375),[5, 10]⟩,
  ⟨(2360,2400),[35, 48, 53]⟩,
  ⟨(2375,2408),[9]⟩,
  ⟨(2384,2423),[43]⟩,
  ⟨(2598,2706),[131, 191, 201]⟩,
  ⟨(2621,2730),[190]⟩,
  ⟨(2634,2646),[4]⟩,
  ⟨(2646,2682),[72, 76]⟩,
  ⟨(2658,2669),[168]⟩,
  ⟨(2658,2694),[33, 46, 95]⟩,
  ⟨(2669,2706),[21, 57]⟩,
  ⟨(2682,2717),[45]⟩,
  ⟨(2884,2940),[108]⟩,
  ⟨(2892,3004),[146, 148, 194]⟩,
  ⟨(2908,2963),[122, 159]⟩,
  ⟨(2915,3028),[132, 135, 138, 147, 188]⟩,
  ⟨(2932,2940),[20, 67, 107, 112, 171, 176]⟩,
  ⟨(2940,2980),[70]⟩,
  ⟨(2956,2963),[106, 111, 121, 164, 170, 175]⟩,
  ⟨(2956,2988),[82, 90, 93]⟩,
  ⟨(2963,3004),[23, 65, 78]⟩,
  ⟨(2980,3011),[30, 34, 39, 49, 81]⟩,
  ⟨(3182,3234),[109, 115, 128, 162, 173, 179]⟩,
  ⟨(3186,3302),[141, 144, 151, 186, 200]⟩,
  ⟨(3209,3326),[137, 142, 149, 185, 189]⟩,
  ⟨(3230,3234),[27, 68, 74]⟩,
  ⟨(3234,3278),[22, 58]⟩,
  ⟨(3254,3257),[12, 19, 28, 60, 69, 73, 119, 126, 157, 165, 177]⟩,
  ⟨(3254,3282),[42, 51, 85, 91, 103]⟩,
  ⟨(3278,3305),[31, 37, 50, 54, 88]⟩,
  ⟨(3480,3528),[117, 123, 129, 160, 167]⟩,
  ⟨(3480,3600),[133, 150, 184, 203]⟩,
  ⟨(3503,3624),[143, 192, 197, 204]⟩,
  ⟨(3551,3552),[26, 62, 75, 79, 125, 158]⟩,
  ⟨(3551,3600),[71]⟩,
  ⟨(3552,3576),[40, 44, 87, 100]⟩,
  ⟨(3576,3599),[38, 52, 97, 101]⟩,
  ⟨(3774,3898),[154, 196]⟩,
  ⟨(3778,3822),[124, 166]⟩,
  ⟨(3797,3922),[140, 145, 152, 153, 199, 202]⟩,
  ⟨(3802,3845),[110, 116, 127, 161, 174, 180]⟩,
  ⟨(3822,3826),[80, 114, 169]⟩,
  ⟨(3845,3850),[113]⟩,
  ⟨(3850,3870),[84, 99]⟩,
  ⟨(3874,3893),[41, 83, 86, 92, 96, 102]⟩,
  ⟨(4068,4196),[198]⟩,
  ⟨(4076,4116),[181]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ff7fffffffff7fffffffffffffbbdffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4091,4220),[155, 195]⟩,
  ⟨(4148,4164),[98]⟩,
  ⟨(4172,4187),[89, 94]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1ff7fffffffff7fffffffffffffbbdffffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 205 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2880
