module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1890
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 303), (280, 279), (299, 298), (305, 303), (305, 303), (305, 303), (305, 303), (305, 303), (280, 279), (271, 270), (299, 298), (299, 298), (305, 303), (313, 313), (305, 303), (299, 298), (280, 279), (305, 303), (299, 298), (313, 313), (280, 279)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1467,1475),[15, 64]⟩,
  ⟨(1505,1513),[29, 82]⟩,
  ⟨(1525,1529),[121]⟩,
  ⟨(1535,1541),[111]⟩,
  ⟨(1760,1768),[3, 7, 16, 26]⟩,
  ⟨(1761,1767),[35, 185]⟩,
  ⟨(1771,1779),[17, 109]⟩,
  ⟨(1808,1818),[11, 55]⟩,
  ⟨(2063,2073),[0, 8, 19, 56, 69, 72]⟩,
  ⟨(2064,2072),[5, 94, 97, 110, 137, 144]⟩,
  ⟨(2074,2084),[1, 123]⟩,
  ⟨(2083,2089),[114, 126]⟩,
  ⟨(2318,2328),[23]⟩,
  ⟨(2366,2378),[37, 43, 46, 83, 89, 95]⟩,
  ⟨(2367,2377),[14, 31, 116, 194]⟩,
  ⟨(2386,2394),[167]⟩,
  ⟨(2396,2406),[125]⟩,
  ⟨(2669,2683),[12, 22, 25, 33, 36, 60, 66, 76, 96, 107]⟩,
  ⟨(2670,2682),[13, 44, 61, 85, 135, 140, 162, 184]⟩,
  ⟨(2689,2699),[118, 136]⟩,
  ⟨(2914,2926),[20]⟩,
  ⟨(2925,2937),[21, 51, 124, 190]⟩,
  ⟨(2962,2976),[30, 99]⟩,
  ⟨(2963,2975),[41, 87, 138, 204]⟩,
  ⟨(2972,2988),[48, 59, 63, 70, 79, 92]⟩,
  ⟨(2973,2987),[2, 27, 38, 68, 71, 84, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2982,2992),[115]⟩,
  ⟨(2992,3004),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3218,3230),[88, 101, 151, 154]⟩,
  ⟨(3227,3243),[49, 104]⟩,
  ⟨(3228,3242),[18, 24, 28, 91, 117, 127, 131, 157]⟩,
  ⟨(3237,3247),[130]⟩,
  ⟨(3247,3259),[134]⟩,
  ⟨(3265,3281),[4, 78]⟩,
  ⟨(3266,3280),[42, 108, 147, 189]⟩,
  ⟨(3276,3292),[9, 57, 120, 173]⟩,
  ⟨(3285,3297),[143, 188]⟩,
  ⟨(3295,3309),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3521,3535),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3530,3548),[73]⟩,
  ⟨(3531,3547),[10, 62, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3568,3586),[34, 40, 52, 86, 103, 106]⟩,
  ⟨(3569,3585),[93, 160]⟩,
  ⟨(3579,3597),[58, 164]⟩,
  ⟨(3598,3614),[146, 206]⟩,
  ⟨(3823,3841),[47, 100]⟩,
  ⟨(3834,3852),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3872,3890),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3882,3902),[65, 171]⟩,
  ⟨(3891,3907),[139, 149, 198, 202]⟩,
  ⟨(3901,3919),[169, 183]⟩,
  ⟨(4127,4145),[102, 141]⟩,
  ⟨(4137,4157),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4146,4162),[156, 199]⟩,
  ⟨(4156,4174),[159, 203]⟩,
  ⟨(4175,4195),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1890
