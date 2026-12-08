module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2226
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 301), (302, 301), (236, 236), (302, 301), (284, 284), (302, 301), (278, 281), (278, 281), (302, 301), (232, 232), (232, 232), (296, 296), (278, 281), (302, 301), (284, 284), (284, 284), (278, 281), (278, 281), (278, 281), (296, 296), (296, 296)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1148,1154),[1, 13, 15]⟩,
  ⟨(1170,1172),[28, 43, 146]⟩,
  ⟨(1624,1628),[90]⟩,
  ⟨(1628,1632),[6, 14]⟩,
  ⟨(1668,1686),[25]⟩,
  ⟨(1704,1716),[11, 17, 27]⟩,
  ⟨(1772,1776),[65, 109, 131]⟩,
  ⟨(1806,1812),[87]⟩,
  ⟨(2180,2190),[105]⟩,
  ⟨(2184,2194),[10, 18]⟩,
  ⟨(2192,2196),[46, 68, 112]⟩,
  ⟨(2196,2200),[36, 49, 55, 77, 115, 150]⟩,
  ⟨(2216,2220),[96, 102, 106]⟩,
  ⟨(2220,2224),[0, 2, 4, 5, 8, 16]⟩,
  ⟨(2228,2230),[3]⟩,
  ⟨(2232,2234),[93, 99]⟩,
  ⟨(2748,2758),[61, 83, 127]⟩,
  ⟨(2752,2762),[34, 53, 57, 75, 123, 154]⟩,
  ⟨(2772,2782),[94, 104]⟩,
  ⟨(2776,2786),[12, 20, 24, 26]⟩,
  ⟨(2784,2788),[52, 58, 62, 74, 80, 84, 118, 124, 128]⟩,
  ⟨(2784,2792),[22]⟩,
  ⟨(2788,2792),[29, 30, 37, 44, 45, 47, 48, 51, 56, 66, 67, 78, 113, 114, 117, 148, 149, 152]⟩,
  ⟨(2788,2796),[97, 101]⟩,
  ⟨(2796,2798),[31, 147]⟩,
  ⟨(2800,2802),[71, 121, 136, 140]⟩,
  ⟨(2820,2822),[9, 19, 23]⟩,
  ⟨(2824,2826),[88, 89, 91, 92, 95, 100]⟩,
  ⟨(3340,3350),[50, 60, 72, 82, 116, 126]⟩,
  ⟨(3344,3354),[35, 42, 54, 59, 63, 64, 76, 86, 125, 129, 156, 160]⟩,
  ⟨(3352,3360),[40, 158]⟩,
  ⟨(3356,3364),[79, 119, 138, 142]⟩,
  ⟨(3376,3384),[7, 21]⟩,
  ⟨(3380,3388),[98, 103, 107, 108]⟩,
  ⟨(3388,3390),[33, 38, 41, 153, 155, 159]⟩,
  ⟨(3392,3394),[69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141]⟩,
  ⟨(3944,3952),[32, 39, 151, 157]⟩,
  ⟨(3948,3956),[81, 85, 120, 130, 139, 143, 144, 145]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2226
