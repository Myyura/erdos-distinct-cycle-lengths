module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1837
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 334), (302, 299), (302, 299), (314, 334), (194, 192), (194, 191), (194, 191), (305, 283), (305, 283), (317, 319), (317, 319), (317, 319), (317, 319), (302, 299), (302, 299), (285, 288), (285, 288), (285, 288), (285, 288), (285, 288), (285, 288)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1208),[143]⟩,
  ⟨(1232,1266),[57, 100]⟩,
  ⟨(1430,1465),[18, 40]⟩,
  ⟨(1489,1502),[6, 13, 44, 50]⟩,
  ⟨(1710,1728),[56]⟩,
  ⟨(1780,1814),[19, 31]⟩,
  ⟨(1838,1852),[8]⟩,
  ⟨(1906,1911),[0, 1, 3, 7, 15, 29, 61, 70, 102, 123, 144, 150]⟩,
  ⟨(2194,2196),[2, 5, 11, 16, 36, 43, 60, 85, 110, 114, 149, 176]⟩,
  ⟨(2356,2384),[27, 39]⟩,
  ⟨(2408,2428),[48]⟩,
  ⟨(2504,2515),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2539,2574),[58, 64, 101, 107]⟩,
  ⟨(2706,2733),[25, 34]⟩,
  ⟨(2760,2806),[17, 33, 158, 169]⟩,
  ⟨(2766,2770),[14, 22, 41, 46, 51, 53, 75, 97, 131, 135, 155, 181]⟩,
  ⟨(2792,2800),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2824,2862),[63, 90, 106, 133]⟩,
  ⟨(2830,2832),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(3048,3091),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3051,3058),[28, 42, 49, 52, 54, 55, 89, 96, 122, 141, 180, 185]⟩,
  ⟨(3115,3120),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3368,3370),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3394,3438),[69, 95, 112, 138]⟩,
  ⟨(3428,3434),[72, 83, 115, 126]⟩,
  ⟨(3430,3434),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3655,3656),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3679,3726),[94, 99, 137, 142]⟩,
  ⟨(3716,3719),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3718,3719),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1837
