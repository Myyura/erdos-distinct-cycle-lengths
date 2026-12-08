module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1830
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 308), (331, 329), (331, 329), (289, 308), (177, 180), (175, 174), (175, 174), (334, 315), (334, 315), (301, 304), (301, 304), (301, 304), (301, 304), (331, 329), (331, 329), (307, 306), (307, 306), (307, 306), (307, 306), (307, 306), (307, 306)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1240,1274),[57, 100]⟩,
  ⟨(1316,1324),[143]⟩,
  ⟨(1523,1526),[6, 13, 44, 50]⟩,
  ⟨(1548,1589),[18, 40]⟩,
  ⟨(1818,1828),[8]⟩,
  ⟨(1836,1842),[56]⟩,
  ⟨(1850,1884),[19, 31]⟩,
  ⟨(1914,1916),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1920,1921),[0, 7, 144, 150]⟩,
  ⟨(2221,2222),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2226,2228),[5, 43, 149, 176]⟩,
  ⟨(2432,2440),[48]⟩,
  ⟨(2462,2498),[27, 39]⟩,
  ⟨(2499,2536),[58, 64, 101, 107]⟩,
  ⟨(2574,2576),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2764,2793),[25, 34]⟩,
  ⟨(2806,2842),[63, 90, 106, 133]⟩,
  ⟨(2823,2830),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2834,2835),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2838,2842),[14, 51, 155, 181]⟩,
  ⟨(2856,2896),[17, 33, 158, 169]⟩,
  ⟨(2880,2883),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(3130,3136),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3140,3142),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3144,3149),[49, 55, 180, 185]⟩,
  ⟨(3162,3203),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3420,3454),[69, 95, 112, 138]⟩,
  ⟨(3472,3474),[72, 83, 115, 126]⟩,
  ⟨(3485,3488),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3492,3497),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3727,3760),[94, 99, 137, 142]⟩,
  ⟨(3778,3781),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3792,3794),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3798,3804),[79, 98, 132, 139, 165, 175, 182, 184]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 186 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 186 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1830
