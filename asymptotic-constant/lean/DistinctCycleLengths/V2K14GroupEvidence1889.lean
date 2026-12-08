module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1889
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 296), (295, 296), (295, 296), (295, 296), (295, 296), (301, 301), (295, 296), (295, 296), (301, 301), (301, 301), (295, 296), (301, 301), (301, 301), (295, 296), (295, 296), (295, 296), (301, 301), (295, 296), (301, 301), (295, 296), (295, 296)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1475,1480),[29, 82]⟩,
  ⟨(1481,1485),[15, 64]⟩,
  ⟨(1487,1490),[111, 121]⟩,
  ⟨(1770,1776),[55]⟩,
  ⟨(1782,1786),[109, 185]⟩,
  ⟨(1788,1791),[3, 7, 16, 17, 26, 35]⟩,
  ⟨(1794,1796),[11]⟩,
  ⟨(2071,2077),[8, 69]⟩,
  ⟨(2077,2082),[0, 1, 56, 94, 110, 137]⟩,
  ⟨(2083,2087),[5, 97, 114, 123, 126, 144]⟩,
  ⟨(2089,2092),[19, 72]⟩,
  ⟨(2366,2373),[37, 43, 89, 95]⟩,
  ⟨(2372,2378),[14, 23, 31, 83]⟩,
  ⟨(2378,2383),[116, 125, 167, 194]⟩,
  ⟨(2384,2388),[46]⟩,
  ⟨(2667,2674),[12, 66, 162, 184]⟩,
  ⟨(2673,2679),[33, 36, 44, 61, 96, 107, 118, 136]⟩,
  ⟨(2679,2684),[13, 22, 76, 85]⟩,
  ⟨(2685,2689),[25, 60, 135, 140]⟩,
  ⟨(2962,2970),[30, 68, 84, 92, 112, 122, 138, 161, 163, 172]⟩,
  ⟨(2968,2975),[59, 63, 70, 71, 79, 87, 115, 124, 142, 150, 168, 175, 190, 196]⟩,
  ⟨(2974,2980),[2, 21, 41, 48, 51, 99, 119, 129, 133, 178, 180, 192]⟩,
  ⟨(2980,2985),[27, 38, 113, 204]⟩,
  ⟨(2986,2990),[20]⟩,
  ⟨(3257,3266),[42, 49, 57, 104, 186, 193]⟩,
  ⟨(3263,3271),[28, 91, 117, 143, 151, 152, 166, 173, 176, 188, 189, 195]⟩,
  ⟨(3269,3276),[24, 101, 120, 130, 131, 134, 147, 155, 157, 158]⟩,
  ⟨(3275,3281),[4, 9, 18, 78, 88, 108]⟩,
  ⟨(3281,3286),[127, 154]⟩,
  ⟨(3552,3562),[40]⟩,
  ⟨(3558,3567),[10, 54, 145, 146, 174, 206]⟩,
  ⟨(3564,3572),[58, 74, 93, 103, 105, 132, 200]⟩,
  ⟨(3570,3577),[6, 34, 45, 52, 62, 86, 98, 106, 160, 164]⟩,
  ⟨(3576,3582),[73, 128, 153, 177, 197]⟩,
  ⟨(3847,3858),[139, 149]⟩,
  ⟨(3853,3863),[39, 81, 169, 183]⟩,
  ⟨(3859,3868),[32, 67, 171, 179, 191, 198, 201, 202]⟩,
  ⟨(3865,3873),[53, 65, 165, 181, 187, 205]⟩,
  ⟨(3871,3878),[47, 50, 75, 100]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777fffbffbff6fefdfffffffffbffbfedfffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4154,4164),[148, 156, 159, 170, 199, 203]⟩,
  ⟨(4160,4169),[80, 90, 141, 182]⟩,
  ⟨(4166,4174),[77, 102]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x777fffbffbff6fefdfffffffffbffbfedfffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 207 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1889
