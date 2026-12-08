module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1873
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 292), (335, 333), (335, 333), (295, 292), (198, 202), (154, 157), (154, 157), (321, 320), (321, 320), (321, 320), (321, 320), (321, 320), (321, 320), (335, 333), (335, 333), (297, 296), (297, 296), (297, 296), (297, 296), (297, 296), (297, 296)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1250,1260),[57, 100]⟩,
  ⟨(1332,1340),[143]⟩,
  ⟨(1528,1533),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1776,1782),[56]⟩,
  ⟨(1872,1878),[8, 19, 31]⟩,
  ⟨(1916,1917),[0, 7, 144, 150]⟩,
  ⟨(1920,1921),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(2212,2214),[5, 43, 149, 176]⟩,
  ⟨(2216,2218),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2464,2472),[27, 39, 48]⟩,
  ⟨(2500,2507),[58, 64, 101, 107]⟩,
  ⟨(2586,2591),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2796,2804),[63, 90, 106, 133]⟩,
  ⟨(2804,2808),[14, 51, 155, 181]⟩,
  ⟨(2808,2812),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2808,2817),[25, 34]⟩,
  ⟨(2852,2856),[17, 33, 158, 169]⟩,
  ⟨(2856,2860),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2882,2888),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(3100,3105),[49, 55, 180, 185]⟩,
  ⟨(3104,3109),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3148,3153),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3152,3157),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3388,3398),[69, 95, 112, 138]⟩,
  ⟨(3436,3446),[72, 83, 115, 126]⟩,
  ⟨(3474,3482),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3522,3530),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3684,3695),[94, 99, 137, 142]⟩,
  ⟨(3732,3743),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3770,3779),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3818,3827),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1873
