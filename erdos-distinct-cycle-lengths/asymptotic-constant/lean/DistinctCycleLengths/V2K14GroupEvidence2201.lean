module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2201
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(285, 298), (324, 318), (324, 318), (285, 298), (206, 211), (206, 211), (206, 211), (319, 301), (319, 301), (280, 282), (280, 282), (280, 282), (280, 282), (324, 318), (324, 318), (296, 298), (296, 298), (296, 298), (296, 298), (296, 298), (296, 298)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1218,1232),[57, 100]⟩,
  ⟨(1272,1296),[143]⟩,
  ⟨(1448,1458),[6, 13, 44, 50]⟩,
  ⟨(1496,1526),[18, 40]⟩,
  ⟨(1712,1724),[8]⟩,
  ⟨(1762,1790),[19, 31]⟩,
  ⟨(1776,1788),[56]⟩,
  ⟨(1916,1919),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1916,1920),[0, 7, 144, 150]⟩,
  ⟨(2212,2217),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2212,2218),[5, 43, 149, 176]⟩,
  ⟨(2304,2320),[48]⟩,
  ⟨(2358,2382),[27, 39]⟩,
  ⟨(2486,2516),[58, 64, 101, 107]⟩,
  ⟨(2555,2564),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2624,2646),[25, 34]⟩,
  ⟨(2772,2781),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2782,2814),[63, 90, 106, 133]⟩,
  ⟨(2804,2813),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2804,2814),[14, 51, 155, 181]⟩,
  ⟨(2820,2850),[17, 33, 158, 169]⟩,
  ⟨(2853,2860),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(3068,3079),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3100,3111),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3100,3112),[49, 55, 180, 185]⟩,
  ⟨(3118,3146),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3374,3410),[69, 95, 112, 138]⟩,
  ⟨(3416,3420),[72, 83, 115, 126]⟩,
  ⟨(3417,3420),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3449,3452),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3670,3708),[94, 99, 137, 142]⟩,
  ⟨(3714,3716),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3715,3716),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3747,3748),[79, 98, 132, 139, 165, 175, 182, 184]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2201
