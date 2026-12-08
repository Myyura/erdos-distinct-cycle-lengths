module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2171
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 305), (279, 280), (298, 299), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (279, 280), (270, 271), (298, 299), (298, 299), (304, 305), (313, 314), (304, 305), (298, 299), (279, 280), (304, 305), (298, 299), (313, 314), (279, 280)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1470,1475),[15, 64]⟩,
  ⟨(1508,1513),[29, 82]⟩,
  ⟨(1526,1531),[121]⟩,
  ⟨(1538,1543),[111]⟩,
  ⟨(1762,1768),[3, 7, 16, 26, 35, 185]⟩,
  ⟨(1774,1780),[17, 109]⟩,
  ⟨(1812,1818),[11, 55]⟩,
  ⟨(2066,2073),[0, 5, 8, 19, 56, 69, 72, 94, 97, 110, 137, 144]⟩,
  ⟨(2078,2085),[1, 123]⟩,
  ⟨(2084,2091),[114, 126]⟩,
  ⟨(2320,2328),[23]⟩,
  ⟨(2370,2378),[14, 31, 37, 43, 46, 83, 89, 95, 116, 194]⟩,
  ⟨(2388,2396),[167]⟩,
  ⟨(2400,2408),[125]⟩,
  ⟨(2674,2683),[12, 13, 22, 25, 33, 36, 44, 60, 61, 66, 76, 85, 96, 107, 135, 140, 162, 184]⟩,
  ⟨(2692,2701),[118, 136]⟩,
  ⟨(2916,2926),[20]⟩,
  ⟨(2928,2938),[21, 51, 124, 190]⟩,
  ⟨(2966,2976),[30, 41, 87, 99, 138, 204]⟩,
  ⟨(2978,2988),[2, 27, 38, 48, 59, 63, 68, 70, 71, 79, 84, 92, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2984,2994),[115]⟩,
  ⟨(2996,3006),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3220,3231),[88, 101, 151, 154]⟩,
  ⟨(3232,3243),[18, 24, 28, 49, 91, 104, 117, 127, 131, 157]⟩,
  ⟨(3238,3249),[130]⟩,
  ⟨(3250,3261),[134]⟩,
  ⟨(3270,3281),[4, 42, 78, 108, 147, 189]⟩,
  ⟨(3282,3293),[9, 57, 120, 173]⟩,
  ⟨(3288,3299),[143, 188]⟩,
  ⟨(3300,3311),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3524,3536),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3536,3548),[10, 62, 73, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3574,3586),[34, 40, 52, 86, 93, 103, 106, 160]⟩,
  ⟨(3586,3598),[58, 164]⟩,
  ⟨(3604,3616),[146, 206]⟩,
  ⟨(3828,3841),[47, 100]⟩,
  ⟨(3840,3853),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3878,3891),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3890,3903),[65, 171]⟩,
  ⟨(3896,3909),[139, 149, 198, 202]⟩,
  ⟨(3908,3921),[169, 183]⟩,
  ⟨(4132,4146),[102, 141]⟩,
  ⟨(4144,4158),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4150,4164),[156, 199]⟩,
  ⟨(4162,4176),[159, 203]⟩,
  ⟨(4182,4196),[80, 90, 148, 170]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2171
