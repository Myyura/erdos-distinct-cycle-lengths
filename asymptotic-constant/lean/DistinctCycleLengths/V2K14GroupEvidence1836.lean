module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1836
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(309, 319), (303, 301), (303, 301), (309, 319), (195, 194), (195, 193), (195, 193), (310, 299), (310, 299), (316, 317), (316, 317), (316, 317), (316, 317), (303, 301), (303, 301), (284, 286), (284, 286), (284, 286), (284, 286), (284, 286), (284, 286)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1212),[143]⟩,
  ⟨(1224,1240),[57, 100]⟩,
  ⟨(1456,1472),[18, 40]⟩,
  ⟨(1484,1492),[6, 13, 44, 50]⟩,
  ⟨(1704,1716),[56]⟩,
  ⟨(1804,1820),[19, 31]⟩,
  ⟨(1832,1840),[8]⟩,
  ⟨(1908,1912),[0, 7, 144, 150]⟩,
  ⟨(1909,1912),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(2194,2196),[5, 43, 149, 176]⟩,
  ⟨(2195,2196),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2376,2388),[27, 39]⟩,
  ⟨(2400,2412),[48]⟩,
  ⟨(2511,2518),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2530,2546),[58, 64, 101, 107]⟩,
  ⟨(2724,2736),[25, 34]⟩,
  ⟨(2764,2766),[14, 51, 155, 181]⟩,
  ⟨(2764,2767),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2792,2816),[17, 33, 158, 169]⟩,
  ⟨(2797,2802),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2814,2832),[63, 90, 106, 133]⟩,
  ⟨(2828,2829),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(3048,3052),[49, 55, 180, 185]⟩,
  ⟨(3048,3053),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3078,3100),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3112,3115),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3369,3370),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3382,3404),[69, 95, 112, 138]⟩,
  ⟨(3430,3434),[72, 83, 115, 126]⟩,
  ⟨(3431,3434),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3654,3655),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3666,3690),[94, 99, 137, 142]⟩,
  ⟨(3716,3718),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3717,3718),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1836
