module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2909
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 305), (308, 305), (236, 236), (308, 305), (284, 284), (308, 305), (272, 276), (272, 276), (308, 305), (232, 232), (232, 232), (296, 296), (272, 276), (308, 305), (284, 284), (284, 284), (272, 276), (272, 276), (272, 276), (296, 296), (296, 296)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1144),[1, 13, 15]⟩,
  ⟨(1178,1184),[28, 43, 146]⟩,
  ⟨(1624,1626),[90]⟩,
  ⟨(1628,1630),[6, 14]⟩,
  ⟨(1632,1656),[25]⟩,
  ⟨(1680,1696),[11, 17, 27]⟩,
  ⟨(1788,1800),[65, 109, 131]⟩,
  ⟨(1830,1848),[87]⟩,
  ⟨(2168,2178),[105]⟩,
  ⟨(2172,2182),[10, 18]⟩,
  ⟨(2192,2194),[46, 68, 112]⟩,
  ⟨(2196,2198),[36, 49, 55, 77, 115, 150]⟩,
  ⟨(2216,2218),[96, 102, 106]⟩,
  ⟨(2220,2222),[0, 2, 4, 5, 8, 16]⟩,
  ⟨(2236,2240),[3]⟩,
  ⟨(2240,2244),[93, 99]⟩,
  ⟨(2736,2746),[61, 83, 127]⟩,
  ⟨(2740,2750),[34, 53, 57, 75, 123, 154]⟩,
  ⟨(2760,2770),[94, 104]⟩,
  ⟨(2764,2774),[12, 20, 24, 26]⟩,
  ⟨(2784,2786),[52, 58, 62, 74, 80, 84, 118, 124, 128]⟩,
  ⟨(2784,2788),[22]⟩,
  ⟨(2788,2790),[29, 30, 37, 44, 45, 47, 48, 51, 56, 66, 67, 78, 113, 114, 117, 148, 149, 152]⟩,
  ⟨(2788,2792),[97, 101]⟩,
  ⟨(2804,2808),[31, 147]⟩,
  ⟨(2808,2812),[71, 121, 136, 140]⟩,
  ⟨(2828,2832),[9, 19, 23]⟩,
  ⟨(2832,2836),[88, 89, 91, 92, 95, 100]⟩,
  ⟨(3328,3338),[50, 60, 72, 82, 116, 126]⟩,
  ⟨(3332,3342),[35, 42, 54, 59, 63, 64, 76, 86, 125, 129, 156, 160]⟩,
  ⟨(3352,3356),[40, 158]⟩,
  ⟨(3356,3360),[79, 119, 138, 142]⟩,
  ⟨(3376,3380),[7, 21]⟩,
  ⟨(3380,3384),[98, 103, 107, 108]⟩,
  ⟨(3396,3400),[33, 38, 41, 153, 155, 159]⟩,
  ⟨(3400,3404),[69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141]⟩,
  ⟨(3944,3948),[32, 39, 151, 157]⟩,
  ⟨(3948,3952),[81, 85, 120, 130, 139, 143, 144, 145]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2909
