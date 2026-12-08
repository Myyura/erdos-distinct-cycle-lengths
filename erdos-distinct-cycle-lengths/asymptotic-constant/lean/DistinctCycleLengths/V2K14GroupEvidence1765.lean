module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1765
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(227, 228), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (262, 300), (299, 300), (299, 300), (300, 300), (299, 300), (336, 300), (262, 300), (336, 300), (299, 300), (299, 300), (299, 300), (299, 300)]
def word : Nat → Nat := fun i => (masks1_74[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1423,1428),[1, 109]⟩,
  ⟨(1495,1500),[7]⟩,
  ⟨(1496,1500),[93, 127]⟩,
  ⟨(1500,1569),[72]⟩,
  ⟨(1648,1728),[29]⟩,
  ⟨(1720,1800),[139]⟩,
  ⟨(1722,1728),[0]⟩,
  ⟨(1794,1800),[3, 10, 115]⟩,
  ⟨(1795,1800),[43, 57]⟩,
  ⟨(1800,1868),[75]⟩,
  ⟨(1947,2028),[36]⟩,
  ⟨(2019,2100),[31, 37, 132, 136]⟩,
  ⟨(2021,2028),[5, 8, 113]⟩,
  ⟨(2093,2100),[2, 6, 11, 110]⟩,
  ⟨(2094,2100),[17, 54, 86, 160]⟩,
  ⟨(2100,2167),[78, 176]⟩,
  ⟨(2320,2328),[9, 117]⟩,
  ⟨(2321,2328),[15, 19, 58, 84]⟩,
  ⟨(2328,2394),[70, 74]⟩,
  ⟨(2392,2400),[111, 205]⟩,
  ⟨(2393,2400),[46, 53, 85, 164]⟩,
  ⟨(2400,2466),[71]⟩,
  ⟨(2617,2700),[145]⟩,
  ⟨(2620,2628),[44, 59, 64, 92, 148, 159]⟩,
  ⟨(2628,2693),[73, 177]⟩,
  ⟨(2691,2700),[119]⟩,
  ⟨(2692,2700),[50, 123]⟩,
  ⟨(2700,2765),[76, 81]⟩,
  ⟨(2844,2928),[33, 39, 134, 137, 140]⟩,
  ⟨(2916,3000),[30, 38, 41, 135, 142]⟩,
  ⟨(2918,2928),[4, 13, 112, 116, 120]⟩,
  ⟨(2919,2928),[52, 125, 155]⟩,
  ⟨(2928,2992),[79, 178, 182]⟩,
  ⟨(2990,3000),[14, 97, 104, 118, 121, 200]⟩,
  ⟨(2991,3000),[20, 66, 89, 94, 96, 126, 128, 150, 156, 161, 167, 171, 191]⟩,
  ⟨(3000,3064),[82, 175]⟩,
  ⟨(3143,3228),[32, 40, 133, 144]⟩,
  ⟨(3215,3300),[35, 141]⟩,
  ⟨(3217,3228),[12, 103, 106, 122, 198]⟩,
  ⟨(3218,3228),[18, 23, 26, 48, 51, 55, 62, 87, 162, 186]⟩,
  ⟨(3228,3291),[77, 80, 174]⟩,
  ⟨(3289,3300),[105, 114, 196, 199]⟩,
  ⟨(3290,3300),[21, 24, 45, 49, 60, 63, 90, 154, 163, 168, 185, 188]⟩,
  ⟨(3300,3363),[173, 184]⟩,
  ⟨(3442,3528),[42, 143]⟩,
  ⟨(3514,3600),[34, 138]⟩,
  ⟨(3516,3528),[98, 204]⟩,
  ⟨(3517,3528),[25, 47, 61, 65, 88, 152, 165, 166, 190]⟩,
  ⟨(3528,3590),[83]⟩,
  ⟨(3588,3600),[100, 202]⟩,
  ⟨(3589,3600),[16, 28, 56, 146, 187]⟩,
  ⟨(3600,3662),[179, 180]⟩,
  ⟨(3815,3828),[101, 195, 203]⟩,
  ⟨(3816,3828),[22, 67, 91, 95, 124, 130, 158, 169, 172, 189, 192, 194]⟩,
  ⟨(3828,3889),[183]⟩,
  ⟨(3887,3900),[99, 102, 206]⟩,
  ⟨(3888,3900),[27, 131, 149, 157]⟩,
  ⟨(3900,3961),[181]⟩,
  ⟨(4114,4128),[107, 197, 201]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7ffdfffffbfffd77fffdffffefffffffffcfffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4115,4128),[68, 129, 147, 151, 170]⟩,
  ⟨(4186,4200),[108]⟩,
  ⟨(4187,4200),[69, 153, 193]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7ffdfffffbfffd77fffdffffefffffffffcfffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1765
