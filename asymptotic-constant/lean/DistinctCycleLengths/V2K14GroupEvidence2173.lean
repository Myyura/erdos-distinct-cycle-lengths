module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2173
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (273, 274), (292, 293), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (273, 274), (265, 265), (292, 293), (292, 293), (298, 299), (307, 307), (298, 299), (292, 293), (273, 274), (298, 299), (292, 293), (307, 307), (273, 274)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1440,1445),[15, 64]⟩,
  ⟨(1478,1483),[29, 82]⟩,
  ⟨(1496,1499),[121]⟩,
  ⟨(1508,1511),[111]⟩,
  ⟨(1726,1732),[3, 7, 16, 26]⟩,
  ⟨(1727,1731),[35, 185]⟩,
  ⟨(1739,1743),[17, 109]⟩,
  ⟨(1776,1782),[11, 55]⟩,
  ⟨(2024,2031),[0, 8, 19, 56, 69, 72]⟩,
  ⟨(2025,2030),[5, 94, 97, 110, 137, 144]⟩,
  ⟨(2037,2042),[1, 123]⟩,
  ⟨(2042,2047),[114, 126]⟩,
  ⟨(2272,2280),[23]⟩,
  ⟨(2322,2330),[37, 43, 46, 83, 89, 95]⟩,
  ⟨(2323,2329),[14, 31, 116, 194]⟩,
  ⟨(2340,2346),[167]⟩,
  ⟨(2352,2358),[125]⟩,
  ⟨(2620,2629),[12, 22, 25, 33, 36, 60, 66, 76, 96, 107]⟩,
  ⟨(2621,2628),[13, 44, 61, 85, 135, 140, 162, 184]⟩,
  ⟨(2638,2645),[118, 136]⟩,
  ⟨(2856,2866),[20]⟩,
  ⟨(2869,2877),[21, 51, 124, 190]⟩,
  ⟨(2906,2916),[30, 99]⟩,
  ⟨(2907,2915),[41, 87, 138, 204]⟩,
  ⟨(2918,2928),[48, 59, 63, 70, 79, 92]⟩,
  ⟨(2919,2927),[2, 27, 38, 68, 71, 84, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2924,2932),[115]⟩,
  ⟨(2936,2944),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3155,3164),[88, 101, 151, 154]⟩,
  ⟨(3166,3177),[49, 104]⟩,
  ⟨(3167,3176),[18, 24, 28, 91, 117, 127, 131, 157]⟩,
  ⟨(3172,3181),[130]⟩,
  ⟨(3184,3193),[134]⟩,
  ⟨(3204,3215),[4, 78]⟩,
  ⟨(3205,3214),[42, 108, 147, 189]⟩,
  ⟨(3217,3226),[9, 57, 120, 173]⟩,
  ⟨(3222,3231),[143, 188]⟩,
  ⟨(3234,3243),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3453,3463),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3464,3476),[73]⟩,
  ⟨(3465,3475),[10, 62, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3502,3514),[34, 40, 52, 86, 103, 106]⟩,
  ⟨(3503,3513),[93, 160]⟩,
  ⟨(3515,3525),[58, 164]⟩,
  ⟨(3532,3542),[146, 206]⟩,
  ⟨(3750,3763),[47, 100]⟩,
  ⟨(3763,3774),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3801,3812),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3813,3824),[65, 171]⟩,
  ⟨(3818,3829),[139, 149, 198, 202]⟩,
  ⟨(3830,3841),[169, 183]⟩,
  ⟨(4049,4061),[102, 141]⟩,
  ⟨(4061,4073),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4066,4078),[156, 199]⟩,
  ⟨(4078,4090),[159, 203]⟩,
  ⟨(4099,4111),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2173
