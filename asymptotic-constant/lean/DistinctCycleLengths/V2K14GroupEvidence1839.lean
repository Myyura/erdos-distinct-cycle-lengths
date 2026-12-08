module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1839
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 297), (300, 297), (239, 242), (307, 305), (288, 288), (307, 305), (285, 287), (285, 287), (307, 305), (225, 224), (225, 224), (272, 272), (285, 287), (307, 305), (288, 288), (288, 288), (285, 287), (285, 287), (285, 287), (272, 272), (272, 272)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1118),[1, 13, 15]⟩,
  ⟨(1170,1176),[43]⟩,
  ⟨(1186,1190),[28, 146]⟩,
  ⟨(1632,1634),[90]⟩,
  ⟨(1641,1642),[6, 14]⟩,
  ⟨(1684,1692),[11, 17, 27]⟩,
  ⟨(1710,1722),[25]⟩,
  ⟨(1780,1790),[65, 109]⟩,
  ⟨(1796,1804),[131]⟩,
  ⟨(1814,1828),[87]⟩,
  ⟨(2176,2178),[96, 102, 106]⟩,
  ⟨(2185,2186),[0, 2, 4, 5, 8, 16]⟩,
  ⟨(2204,2206),[105]⟩,
  ⟨(2208,2210),[46, 68, 112]⟩,
  ⟨(2211,2216),[10, 18]⟩,
  ⟨(2217,2218),[36, 49, 55, 77, 115, 150]⟩,
  ⟨(2226,2234),[3]⟩,
  ⟨(2252,2255),[93, 99]⟩,
  ⟨(2748,2750),[94, 104]⟩,
  ⟨(2752,2754),[52, 58, 62, 74, 80, 84, 118, 124, 128]⟩,
  ⟨(2755,2760),[12, 20, 24, 26]⟩,
  ⟨(2761,2762),[29, 30, 37, 44, 45, 47, 48, 51, 56, 66, 67, 78, 113, 114, 117, 148, 149, 152]⟩,
  ⟨(2770,2778),[9, 19, 23]⟩,
  ⟨(2780,2782),[61, 83, 127]⟩,
  ⟨(2787,2792),[34, 53, 57, 75, 123, 154]⟩,
  ⟨(2796,2799),[88, 89, 91, 92, 95, 100]⟩,
  ⟨(2800,2804),[22]⟩,
  ⟨(2802,2810),[31, 147]⟩,
  ⟨(2825,2826),[97, 101]⟩,
  ⟨(2828,2831),[71, 121, 136, 140]⟩,
  ⟨(3324,3326),[50, 60, 72, 82, 116, 126]⟩,
  ⟨(3331,3336),[35, 42, 54, 59, 63, 64, 76, 86, 125, 129, 156, 160]⟩,
  ⟨(3344,3348),[7, 21]⟩,
  ⟨(3346,3354),[33, 38, 41, 153, 155, 159]⟩,
  ⟨(3369,3370),[98, 103, 107, 108]⟩,
  ⟨(3372,3375),[69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141]⟩,
  ⟨(3376,3380),[40, 158]⟩,
  ⟨(3401,3402),[79, 119, 138, 142]⟩,
  ⟨(3920,3924),[32, 39, 151, 157]⟩,
  ⟨(3945,3946),[81, 85, 120, 130, 139, 143, 144, 145]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1839
