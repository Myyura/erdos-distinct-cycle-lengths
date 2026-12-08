module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2628
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 275), (298, 299), (298, 299), (286, 287), (274, 275), (310, 311), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299)]
def word : Nat → Nat := fun i => (masks1_57[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1442,1447),[1]⟩,
  ⟨(1454,1459),[29, 107]⟩,
  ⟨(1490,1495),[89, 178]⟩,
  ⟨(1502,1507),[7, 15]⟩,
  ⟨(1740,1746),[0]⟩,
  ⟨(1752,1758),[113]⟩,
  ⟨(1788,1794),[3, 26, 95, 135]⟩,
  ⟨(1800,1806),[10]⟩,
  ⟨(2038,2045),[5]⟩,
  ⟨(2050,2057),[8, 30, 68, 108, 111]⟩,
  ⟨(2062,2069),[52]⟩,
  ⟨(2086,2093),[2, 6, 25, 98, 139, 167]⟩,
  ⟨(2098,2105),[11, 18, 82]⟩,
  ⟨(2336,2344),[134]⟩,
  ⟨(2348,2356),[9, 16, 31, 59, 60, 66, 70, 80, 109, 196]⟩,
  ⟨(2360,2368),[36, 54, 115, 123]⟩,
  ⟨(2384,2392),[22, 158]⟩,
  ⟨(2396,2404),[81, 101, 160, 164]⟩,
  ⟨(2634,2643),[24, 88, 93, 97]⟩,
  ⟨(2646,2655),[130, 131]⟩,
  ⟨(2658,2667),[38, 117, 125]⟩,
  ⟨(2682,2691),[94, 136, 174]⟩,
  ⟨(2694,2703),[142, 146]⟩,
  ⟨(2932,2942),[4, 23, 27, 96, 137, 176]⟩,
  ⟨(2944,2954),[13, 20, 32, 34, 35, 49, 71, 110, 114, 129, 189, 197]⟩,
  ⟨(2956,2966),[116, 118, 119]⟩,
  ⟨(2980,2990),[90, 92, 99, 138, 173, 177]⟩,
  ⟨(2992,3002),[14, 17, 21, 85, 104, 143, 151, 179]⟩,
  ⟨(3230,3241),[140, 168]⟩,
  ⟨(3242,3253),[12, 19, 33, 47, 50, 61, 62, 64, 69, 72, 83, 102, 112, 127, 141, 149, 162, 165, 195, 198]⟩,
  ⟨(3254,3265),[37, 42, 53, 56, 74, 75, 77, 120, 121, 183, 184, 186, 202]⟩,
  ⟨(3278,3289),[28, 155, 170]⟩,
  ⟨(3290,3301),[86, 105, 150, 163]⟩,
  ⟨(3528,3540),[157, 172]⟩,
  ⟨(3540,3552),[48, 63, 67, 84, 100, 103, 132, 133, 144, 147, 161, 193, 194]⟩,
  ⟨(3552,3564),[39, 44, 55, 58, 76, 79, 124, 185, 188, 204]⟩,
  ⟨(3576,3588),[154, 169]⟩,
  ⟨(3588,3600),[148]⟩,
  ⟨(3826,3839),[91, 156, 171, 175]⟩,
  ⟨(3838,3851),[65, 73, 87, 106, 128, 145, 181, 190, 192, 199]⟩,
  ⟨(3850,3863),[40, 41, 43, 45, 46, 57, 78, 122, 126, 187, 200]⟩,
  ⟨(3874,3887),[159]⟩,
  ⟨(3886,3899),[166, 182]⟩,
  ⟨(4124,4138),[153]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x15ff7feffffffefffffffffffffffffffffffff7ffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4136,4150),[51, 152, 180, 191]⟩,
  ⟨(4148,4162),[201, 203]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x15ff7feffffffefffffffffffffffffffffffff7ffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2628
