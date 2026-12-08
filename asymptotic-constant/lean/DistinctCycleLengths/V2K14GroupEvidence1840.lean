module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1840
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 302), (305, 302), (242, 245), (312, 310), (292, 292), (312, 310), (288, 290), (288, 290), (312, 310), (229, 228), (229, 228), (276, 276), (288, 290), (312, 310), (292, 292), (292, 292), (288, 290), (288, 290), (288, 290), (276, 276), (276, 276)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1132),[1, 13, 15]⟩,
  ⟨(1188,1194),[43]⟩,
  ⟨(1204,1208),[28, 146]⟩,
  ⟨(1656,1658),[90]⟩,
  ⟨(1664,1665),[6, 14]⟩,
  ⟨(1704,1712),[11, 17, 27]⟩,
  ⟨(1728,1740),[25]⟩,
  ⟨(1808,1818),[65, 109]⟩,
  ⟨(1824,1832),[131]⟩,
  ⟨(1844,1858),[87]⟩,
  ⟨(2208,2210),[96, 102, 106]⟩,
  ⟨(2216,2217),[0, 2, 4, 5, 8, 16]⟩,
  ⟨(2234,2236),[105]⟩,
  ⟨(2240,2242),[46, 68, 112]⟩,
  ⟨(2240,2245),[10, 18]⟩,
  ⟨(2248,2249),[36, 49, 55, 77, 115, 150]⟩,
  ⟨(2260,2268),[3]⟩,
  ⟨(2285,2288),[93, 99]⟩,
  ⟨(2786,2788),[94, 104]⟩,
  ⟨(2792,2794),[52, 58, 62, 74, 80, 84, 118, 124, 128]⟩,
  ⟨(2792,2797),[12, 20, 24, 26]⟩,
  ⟨(2800,2801),[29, 30, 37, 44, 45, 47, 48, 51, 56, 66, 67, 78, 113, 114, 117, 148, 149, 152]⟩,
  ⟨(2812,2820),[9, 19, 23]⟩,
  ⟨(2818,2820),[61, 83, 127]⟩,
  ⟨(2824,2829),[34, 53, 57, 75, 123, 154]⟩,
  ⟨(2837,2840),[88, 89, 91, 92, 95, 100]⟩,
  ⟨(2840,2844),[22]⟩,
  ⟨(2844,2852),[31, 147]⟩,
  ⟨(2864,2865),[97, 101]⟩,
  ⟨(2869,2872),[71, 121, 136, 140]⟩,
  ⟨(3370,3372),[50, 60, 72, 82, 116, 126]⟩,
  ⟨(3376,3381),[35, 42, 54, 59, 63, 64, 76, 86, 125, 129, 156, 160]⟩,
  ⟨(3392,3396),[7, 21]⟩,
  ⟨(3396,3404),[33, 38, 41, 153, 155, 159]⟩,
  ⟨(3416,3417),[98, 103, 107, 108]⟩,
  ⟨(3421,3424),[69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141]⟩,
  ⟨(3424,3428),[40, 158]⟩,
  ⟨(3448,3449),[79, 119, 138, 142]⟩,
  ⟨(3976,3980),[32, 39, 151, 157]⟩,
  ⟨(4000,4001),[81, 85, 120, 130, 139, 143, 144, 145]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 161 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 161 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1840
