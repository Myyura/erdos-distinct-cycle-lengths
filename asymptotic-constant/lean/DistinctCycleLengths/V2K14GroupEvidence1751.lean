module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1751
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(316, 320), (316, 320), (316, 320), (316, 320), (208, 208), (208, 208), (147, 147), (300, 292), (300, 292), (300, 292), (300, 292), (349, 341), (349, 341), (316, 320), (316, 320), (280, 286), (280, 286), (280, 286), (280, 286), (280, 286), (280, 286)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1264,1280),[57, 100, 143]⟩,
  ⟨(1440,1442),[13, 18, 40, 44]⟩,
  ⟨(1538,1540),[6, 50]⟩,
  ⟨(1680,1716),[56]⟩,
  ⟨(1740,1760),[31]⟩,
  ⟨(1838,1858),[8, 19]⟩,
  ⟨(1914,1916),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1926,1928),[1, 29, 102, 123]⟩,
  ⟨(2196,2200),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2208,2212),[11, 16, 110, 114]⟩,
  ⟨(2312,2320),[27]⟩,
  ⟨(2410,2418),[39, 48]⟩,
  ⟨(2548,2554),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2560,2566),[59, 80, 145, 166]⟩,
  ⟨(2708,2738),[25, 34]⟩,
  ⟨(2756,2772),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2768,2784),[41, 46, 131, 135]⟩,
  ⟨(2784,2796),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2828,2840),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2840,2852),[67, 71, 153, 157]⟩,
  ⟨(2894,2906),[4, 23, 105, 119]⟩,
  ⟨(3036,3058),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3048,3070),[28, 54, 122, 141]⟩,
  ⟨(3070,3076),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3180,3186),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3388,3412),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3400,3424),[88, 92, 174, 178]⟩,
  ⟨(3424,3428),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3534,3538),[62, 76, 148, 162]⟩,
  ⟨(3668,3698),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3680,3710),[79, 98, 165, 184]⟩,
  ⟨(3708,3710),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3818,3820),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1751
