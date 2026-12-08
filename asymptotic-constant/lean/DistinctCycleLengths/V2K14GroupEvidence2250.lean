module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2250
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 266), (319, 315), (319, 315), (294, 294), (249, 250), (319, 315), (196, 196), (196, 196), (249, 250), (322, 323), (322, 323), (298, 299), (298, 299), (270, 266), (319, 315), (322, 323), (322, 323), (322, 323), (298, 299), (298, 299), (322, 323)]
def word : Nat → Nat := fun i => (masks1_93[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1260,1276),[57]⟩,
  ⟨(1456,1472),[100, 150]⟩,
  ⟨(1562,1567),[2, 11, 48, 52]⟩,
  ⟨(1649,1654),[1, 3, 127, 163]⟩,
  ⟨(1758,1763),[16, 36]⟩,
  ⟨(1836,1842),[14]⟩,
  ⟨(1932,1938),[51]⟩,
  ⟨(1943,1948),[4, 9, 15, 29, 61, 66, 103, 152]⟩,
  ⟨(1972,1976),[0, 7, 118, 185]⟩,
  ⟨(2032,2038),[17, 32]⟩,
  ⟨(2266,2270),[5, 20, 38, 43, 62, 90, 107, 151]⟩,
  ⟨(2279,2292),[59, 60, 113, 176]⟩,
  ⟨(2480,2488),[49]⟩,
  ⟨(2570,2572),[6, 13, 122, 180]⟩,
  ⟨(2573,2586),[70, 80, 102, 153]⟩,
  ⟨(2602,2614),[58, 64, 134, 167]⟩,
  ⟨(2618,2620),[44, 50, 136, 166]⟩,
  ⟨(2631,2642),[114, 132, 164, 183]⟩,
  ⟨(2676,2684),[26, 39]⟩,
  ⟨(2769,2782),[104, 109, 154, 159]⟩,
  ⟨(2864,2866),[25, 33, 106, 162]⟩,
  ⟨(2893,2894),[10, 12, 45, 47, 119, 139, 175, 181]⟩,
  ⟨(2896,2908),[73, 86, 101, 157]⟩,
  ⟨(2906,2916),[115, 128, 165, 179]⟩,
  ⟨(2912,2914),[8, 18, 40, 56, 65, 99, 141, 195]⟩,
  ⟨(2941,2942),[53, 55, 121, 184]⟩,
  ⟨(2950,2959),[27, 35]⟩,
  ⟨(3060,3062),[19, 31, 72, 82]⟩,
  ⟨(3092,3104),[105, 140, 155, 190]⟩,
  ⟨(3187,3188),[21, 28, 34, 42, 110, 142, 161, 194]⟩,
  ⟨(3200,3210),[63, 69, 129, 171]⟩,
  ⟨(3235,3236),[24, 37, 46, 54, 93, 97, 148, 196]⟩,
  ⟨(3248,3258),[91, 95, 116, 187]⟩,
  ⟨(3298,3308),[117, 178]⟩,
  ⟨(3383,3384),[22, 23, 30, 41, 75, 76, 81, 88]⟩,
  ⟨(3494,3504),[78, 83, 112, 156]⟩,
  ⟨(3523,3532),[67, 68, 92, 94, 126, 130, 168, 189]⟩,
  ⟨(3542,3552),[71, 87, 145, 191]⟩,
  ⟨(3552,3560),[124, 135, 173, 186]⟩,
  ⟨(3571,3580),[96, 98, 133, 170]⟩,
  ⟨(3621,3630),[120, 138, 169, 177]⟩,
  ⟨(3738,3748),[108, 149, 158, 199]⟩,
  ⟨(3817,3826),[74, 79, 84, 89, 111, 144, 160, 192]⟩,
  ⟨(3827,3834),[125, 131, 174, 182]⟩,
  ⟨(3865,3874),[77, 85, 146, 198]⟩,
  ⟨(3944,3952),[123, 137, 172, 188]⟩,
  ⟨(4061,4070),[143, 147, 193, 197]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 200 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 200 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2250
