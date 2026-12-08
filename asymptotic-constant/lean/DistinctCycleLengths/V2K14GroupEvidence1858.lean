module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1858
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 339), (288, 285), (288, 285), (342, 339), (162, 162), (216, 216), (216, 216), (300, 302), (300, 302), (300, 302), (300, 302), (300, 302), (300, 302), (288, 285), (288, 285), (300, 303), (300, 303), (300, 303), (300, 303), (300, 303), (300, 303)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1152),[143]⟩,
  ⟨(1248,1260),[57, 100]⟩,
  ⟨(1500,1513),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1800,1814),[8, 19, 31]⟩,
  ⟨(1800,1818),[56]⟩,
  ⟨(1908,1909),[0, 1, 3, 7, 15, 29, 61, 70, 102, 123, 144, 150]⟩,
  ⟨(2208,2212),[2, 5, 11, 16, 36, 43, 60, 85, 110, 114, 149, 176]⟩,
  ⟨(2400,2420),[27, 39, 48]⟩,
  ⟨(2479,2484),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2587,2592),[58, 64, 101, 107]⟩,
  ⟨(2700,2721),[25, 34]⟩,
  ⟨(2782,2784),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2808,2816),[4, 9, 17, 23, 30, 33, 65, 81, 105, 119, 158, 169]⟩,
  ⟨(2808,2818),[14, 22, 41, 46, 51, 53, 75, 97, 131, 135, 155, 181]⟩,
  ⟨(2890,2892),[63, 90, 106, 133]⟩,
  ⟨(3108,3119),[10, 12, 20, 21, 24, 26, 32, 35, 37, 38, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136, 159, 164, 168, 173]⟩,
  ⟨(3108,3121),[28, 42, 49, 52, 54, 55, 89, 96, 122, 141, 180, 185]⟩,
  ⟨(3384,3386),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3384,3388),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3492,3494),[72, 83, 115, 126]⟩,
  ⟨(3492,3496),[69, 95, 112, 138]⟩,
  ⟨(3684,3689),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3684,3691),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3792,3797),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3792,3799),[94, 99, 137, 142]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1858
