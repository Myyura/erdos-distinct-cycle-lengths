module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2190
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 307), (305, 307), (305, 307), (305, 307), (182, 178), (182, 178), (230, 230), (319, 317), (319, 317), (319, 317), (319, 317), (273, 271), (273, 271), (305, 307), (305, 307), (307, 310), (307, 310), (307, 310), (307, 310), (307, 310), (307, 310)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1220,1228),[57, 100, 143]⟩,
  ⟨(1467,1472),[6, 50]⟩,
  ⟨(1559,1564),[13, 18, 40, 44]⟩,
  ⟨(1796,1798),[8, 19]⟩,
  ⟨(1842,1860),[56]⟩,
  ⟨(1888,1890),[31]⟩,
  ⟨(1914,1919),[1, 29, 102, 123]⟩,
  ⟨(1920,1921),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(2224,2226),[11, 16, 110, 114]⟩,
  ⟨(2228,2230),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2412,2416),[39, 48]⟩,
  ⟨(2504,2508),[27]⟩,
  ⟨(2528,2529),[59, 80, 145, 166]⟩,
  ⟨(2531,2534),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2740,2743),[25, 34]⟩,
  ⟨(2766,2772),[4, 23, 105, 119]⟩,
  ⟨(2836,2838),[67, 71, 153, 157]⟩,
  ⟨(2838,2844),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2840,2844),[41, 46, 131, 135]⟩,
  ⟨(2842,2850),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2864,2866),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(3076,3079),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3147,3154),[28, 54, 122, 141]⟩,
  ⟨(3149,3160),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3173,3174),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3380,3382),[62, 76, 148, 162]⟩,
  ⟨(3450,3458),[88, 92, 174, 178]⟩,
  ⟨(3452,3464),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3476,3478),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3689,3690),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3757,3768),[79, 98, 165, 184]⟩,
  ⟨(3759,3774),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3783,3788),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2190
