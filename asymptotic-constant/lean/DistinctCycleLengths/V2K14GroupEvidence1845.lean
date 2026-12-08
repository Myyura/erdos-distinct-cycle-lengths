module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1845
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(323, 321), (323, 321), (323, 321), (323, 321), (176, 179), (172, 175), (172, 175), (315, 314), (315, 314), (315, 314), (315, 314), (315, 314), (315, 314), (323, 321), (323, 321), (291, 290), (291, 290), (291, 290), (291, 290), (291, 290), (291, 290)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1284,1292),[57, 100, 143]⟩,
  ⟨(1498,1503),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1740,1746),[56]⟩,
  ⟨(1836,1842),[8, 19, 31]⟩,
  ⟨(1910,1911),[0, 7, 144, 150]⟩,
  ⟨(1914,1915),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(2200,2202),[5, 43, 149, 176]⟩,
  ⟨(2204,2206),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2416,2424),[27, 39, 48]⟩,
  ⟨(2552,2557),[58, 64, 101, 107]⟩,
  ⟨(2556,2561),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2754,2763),[25, 34]⟩,
  ⟨(2780,2784),[14, 51, 155, 181]⟩,
  ⟨(2784,2788),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2828,2832),[17, 33, 158, 169]⟩,
  ⟨(2832,2836),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2842,2848),[63, 90, 106, 133]⟩,
  ⟨(2846,2852),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(3070,3075),[49, 55, 180, 185]⟩,
  ⟨(3074,3079),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3118,3123),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3122,3127),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3422,3430),[69, 95, 112, 138]⟩,
  ⟨(3426,3434),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3470,3478),[72, 83, 115, 126]⟩,
  ⟨(3474,3482),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3712,3721),[94, 99, 137, 142]⟩,
  ⟨(3716,3725),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3760,3769),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3764,3773),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1845
