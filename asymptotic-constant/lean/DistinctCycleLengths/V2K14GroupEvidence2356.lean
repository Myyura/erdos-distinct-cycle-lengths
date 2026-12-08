module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2356
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 329), (297, 299), (298, 300), (317, 329), (298, 301), (297, 299), (298, 300), (297, 299), (297, 299), (297, 299), (297, 299), (275, 267), (298, 300), (298, 300), (297, 299), (275, 268), (297, 299), (297, 299), (297, 299), (297, 299), (297, 299)]
def word : Nat → Nat := fun i => (masks1_40[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1485,1495),[68]⟩,
  ⟨(1485,1496),[107]⟩,
  ⟨(1485,1497),[29]⟩,
  ⟨(1487,1497),[8, 15, 163]⟩,
  ⟨(1732,1739),[45, 184]⟩,
  ⟨(1781,1794),[1]⟩,
  ⟨(1781,1795),[44]⟩,
  ⟨(1782,1794),[27]⟩,
  ⟨(1782,1796),[43]⟩,
  ⟨(1784,1796),[3, 115]⟩,
  ⟨(1823,1855),[0, 57]⟩,
  ⟨(2031,2036),[31, 35, 53, 144]⟩,
  ⟨(2078,2094),[83]⟩,
  ⟨(2079,2093),[72]⟩,
  ⟨(2079,2094),[9]⟩,
  ⟨(2080,2095),[157]⟩,
  ⟨(2081,2095),[12, 19, 110, 159]⟩,
  ⟨(2120,2154),[7, 11, 16, 109]⟩,
  ⟨(2330,2333),[204]⟩,
  ⟨(2374,2391),[130]⟩,
  ⟨(2375,2393),[39]⟩,
  ⟨(2376,2393),[2, 63, 167]⟩,
  ⟨(2377,2394),[5]⟩,
  ⟨(2378,2394),[24, 58, 62, 170, 173]⟩,
  ⟨(2417,2453),[61]⟩,
  ⟨(2629,2630),[139]⟩,
  ⟨(2631,2632),[194, 197]⟩,
  ⟨(2671,2690),[143]⟩,
  ⟨(2672,2692),[105]⟩,
  ⟨(2673,2693),[33, 51, 55]⟩,
  ⟨(2674,2693),[10, 17, 108, 161]⟩,
  ⟨(2674,2694),[30, 50, 145]⟩,
  ⟨(2675,2693),[65, 180]⟩,
  ⟨(2714,2752),[69, 71]⟩,
  ⟨(2716,2754),[112]⟩,
  ⟨(2927,2928),[42, 91, 101]⟩,
  ⟨(2929,2930),[38, 48, 131, 150, 187]⟩,
  ⟨(2966,2987),[46]⟩,
  ⟨(2968,2989),[37]⟩,
  ⟨(2970,2991),[59, 172]⟩,
  ⟨(2970,2992),[40, 96, 185]⟩,
  ⟨(2971,2992),[25, 114, 117, 120, 168, 171]⟩,
  ⟨(2971,2993),[36, 95, 98, 132, 135, 152]⟩,
  ⟨(2972,2992),[77, 118, 122, 125]⟩,
  ⟨(2972,2994),[47]⟩,
  ⟨(2974,2994),[166]⟩,
  ⟨(3011,3051),[26, 81, 169]⟩,
  ⟨(3013,3053),[4, 23, 116, 121, 165]⟩,
  ⟨(3224,3227),[56, 86]⟩,
  ⟨(3226,3229),[137, 192]⟩,
  ⟨(3263,3286),[85]⟩,
  ⟨(3265,3288),[32, 52, 88, 191, 195]⟩,
  ⟨(3267,3290),[13, 18, 22, 70, 73]⟩,
  ⟨(3267,3291),[84, 146]⟩,
  ⟨(3268,3291),[14, 21, 66, 181]⟩,
  ⟨(3268,3292),[34, 54, 87, 189]⟩,
  ⟨(3269,3291),[75, 129, 183]⟩,
  ⟨(3269,3292),[158, 162]⟩,
  ⟨(3269,3293),[196]⟩,
  ⟨(3271,3293),[113]⟩,
  ⟨(3308,3350),[20]⟩,
  ⟨(3310,3352),[74, 127, 160]⟩,
  ⟨(3521,3526),[97]⟩,
  ⟨(3523,3528),[134, 153, 200]⟩,
  ⟨(3560,3585),[41]⟩,
  ⟨(3562,3587),[49, 100, 133, 151, 154, 203]⟩,
  ⟨(3564,3589),[28, 80]⟩,
  ⟨(3564,3590),[90, 99, 206]⟩,
  ⟨(3565,3590),[60, 64]⟩,
  ⟨(3565,3591),[93, 186, 205]⟩,
  ⟨(3566,3591),[6, 164]⟩,
  ⟨(3566,3592),[202]⟩,
  ⟨(3567,3592),[175]⟩,
  ⟨(3605,3649),[78, 174]⟩,
  ⟨(3607,3651),[119, 124]⟩,
  ⟨(3820,3827),[89, 104]⟩,
  ⟨(3857,3884),[106]⟩,
  ⟨(3859,3886),[140, 198]⟩,
  ⟨(3861,3888),[147]⟩,
  ⟨(3861,3889),[141]⟩,
  ⟨(3862,3889),[76, 128, 178]⟩,
  ⟨(3862,3890),[103, 142, 193]⟩,
  ⟨(3863,3890),[67, 177]⟩,
  ⟨(3863,3891),[102, 149, 190]⟩,
  ⟨(3864,3891),[111, 126]⟩,
  ⟨(3864,3892),[138, 148]⟩,
  ⟨(3904,3950),[179, 182]⟩,
  ⟨(4156,4185),[92, 94]⟩,
  ⟨(4158,4187),[82, 188, 199]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7dfffffeffffe7fffefff7ffffffffff7fffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4159,4188),[79, 123]⟩,
  ⟨(4159,4189),[156]⟩,
  ⟨(4160,4189),[176]⟩,
  ⟨(4160,4190),[136, 155]⟩,
  ⟨(4161,4191),[201]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7dfffffeffffe7fffefff7ffffffffff7fffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2356
