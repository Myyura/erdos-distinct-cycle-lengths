module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1848
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 276), (342, 344), (342, 344), (272, 276), (210, 204), (140, 136), (140, 136), (330, 328), (330, 328), (330, 328), (330, 328), (330, 328), (330, 328), (342, 344), (342, 344), (291, 294), (291, 294), (291, 294), (291, 294), (291, 294), (291, 294)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1240),[57, 100]⟩,
  ⟨(1368,1376),[143]⟩,
  ⟨(1533,1538),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1746,1764),[56]⟩,
  ⟨(1900,1902),[8, 19, 31]⟩,
  ⟨(1910,1915),[0, 1, 3, 7, 15, 29, 61, 70, 102, 123, 144, 150]⟩,
  ⟨(2204,2206),[2, 5, 11, 16, 36, 43, 60, 85, 110, 114, 149, 176]⟩,
  ⟨(2459,2462),[58, 64, 101, 107]⟩,
  ⟨(2484,2488),[27, 39, 48]⟩,
  ⟨(2598,2599),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2750,2756),[63, 90, 106, 133]⟩,
  ⟨(2788,2792),[14, 22, 41, 46, 51, 53, 75, 97, 131, 135, 155, 181]⟩,
  ⟨(2850,2853),[25, 34]⟩,
  ⟨(2860,2866),[4, 9, 17, 23, 30, 33, 65, 81, 105, 119, 158, 169]⟩,
  ⟨(2890,2892),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(3079,3086),[28, 42, 49, 52, 54, 55, 89, 96, 122, 141, 180, 185]⟩,
  ⟨(3154,3157),[10, 12, 20, 21, 24, 26, 32, 35, 37, 38, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136, 159, 164, 168, 173]⟩,
  ⟨(3332,3344),[69, 95, 112, 138]⟩,
  ⟨(3410,3412),[72, 83, 115, 126]⟩,
  ⟨(3472,3480),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3548,3550),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3623,3638),[94, 99, 137, 142]⟩,
  ⟨(3701,3706),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3763,3774),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3841,3842),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1848
