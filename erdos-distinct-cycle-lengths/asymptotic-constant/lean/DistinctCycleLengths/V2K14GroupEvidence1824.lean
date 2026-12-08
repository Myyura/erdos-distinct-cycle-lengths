module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1824
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 331), (305, 302), (305, 302), (311, 331), (193, 190), (178, 181), (178, 181), (303, 279), (303, 279), (309, 308), (309, 308), (309, 308), (309, 308), (305, 302), (305, 302), (318, 321), (318, 321), (318, 321), (318, 321), (318, 321), (318, 321)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1208,1220),[143]⟩,
  ⟨(1232,1266),[57, 100]⟩,
  ⟨(1521,1560),[18, 40]⟩,
  ⟨(1572,1579),[6, 13, 44, 50]⟩,
  ⟨(1816,1860),[19, 31]⟩,
  ⟨(1872,1874),[8]⟩,
  ⟨(1902,1903),[0, 7, 144, 150]⟩,
  ⟨(1908,1926),[56]⟩,
  ⟨(1912,1917),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(2220,2224),[5, 43, 149, 176]⟩,
  ⟨(2233,2235),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2458,2496),[27, 39]⟩,
  ⟨(2508,2516),[48]⟩,
  ⟨(2516,2527),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2524,2565),[58, 64, 101, 107]⟩,
  ⟨(2753,2796),[25, 34]⟩,
  ⟨(2782,2826),[17, 33, 158, 169]⟩,
  ⟨(2837,2845),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2842,2886),[63, 90, 106, 133]⟩,
  ⟨(2849,2853),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2856,2866),[14, 51, 155, 181]⟩,
  ⟨(2871,2875),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(3103,3144),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3170,3171),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3174,3187),[49, 55, 180, 185]⟩,
  ⟨(3189,3196),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3444,3448),[72, 83, 115, 126]⟩,
  ⟨(3453,3463),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3478,3528),[69, 95, 112, 138]⟩,
  ⟨(3479,3481),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3765,3766),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3774,3781),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3796,3849),[94, 99, 137, 142]⟩,
  ⟨(3799,3800),[79, 98, 132, 139, 165, 175, 182, 184]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1824
