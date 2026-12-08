module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2176
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 300), (302, 300), (235, 235), (302, 300), (283, 283), (302, 300), (279, 282), (279, 282), (302, 300), (231, 231), (231, 231), (295, 295), (279, 282), (302, 300), (283, 283), (283, 283), (279, 282), (279, 282), (279, 282), (295, 295), (295, 295)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1148,1154),[1, 13, 15]⟩,
  ⟨(1166,1170),[28, 43, 146]⟩,
  ⟨(1624,1626),[90]⟩,
  ⟨(1628,1630),[6, 14]⟩,
  ⟨(1674,1692),[25]⟩,
  ⟨(1706,1718),[11, 17, 27]⟩,
  ⟨(1766,1774),[65, 109, 131]⟩,
  ⟨(1800,1812),[87]⟩,
  ⟨(2182,2190),[105]⟩,
  ⟨(2186,2194),[10, 18]⟩,
  ⟨(2190,2192),[46, 68, 112]⟩,
  ⟨(2194,2196),[36, 49, 55, 77, 115, 150]⟩,
  ⟨(2214,2216),[96, 102, 106]⟩,
  ⟨(2218,2220),[0, 2, 4, 5, 8, 16]⟩,
  ⟨(2226,2228),[3]⟩,
  ⟨(2230,2232),[93, 99]⟩,
  ⟨(2748,2756),[61, 83, 127]⟩,
  ⟨(2752,2760),[34, 53, 57, 75, 123, 154]⟩,
  ⟨(2772,2780),[94, 104]⟩,
  ⟨(2776,2784),[12, 20, 24, 26]⟩,
  ⟨(2780,2782),[52, 58, 62, 74, 80, 84, 118, 124, 128]⟩,
  ⟨(2784,2786),[29, 30, 37, 44, 45, 47, 48, 51, 56, 66, 67, 78, 113, 114, 117, 148, 149, 152]⟩,
  ⟨(2786,2790),[22]⟩,
  ⟨(2790,2794),[97, 101]⟩,
  ⟨(2792,2794),[31, 147]⟩,
  ⟨(2796,2798),[71, 121, 136, 140]⟩,
  ⟨(2816,2818),[9, 19, 23]⟩,
  ⟨(2820,2822),[88, 89, 91, 92, 95, 100]⟩,
  ⟨(3338,3346),[50, 60, 72, 82, 116, 126]⟩,
  ⟨(3342,3350),[35, 42, 54, 59, 63, 64, 76, 86, 125, 129, 156, 160]⟩,
  ⟨(3352,3356),[40, 158]⟩,
  ⟨(3356,3360),[79, 119, 138, 142]⟩,
  ⟨(3376,3380),[7, 21]⟩,
  ⟨(3380,3384),[98, 103, 107, 108]⟩,
  ⟨(3382,3384),[33, 38, 41, 153, 155, 159]⟩,
  ⟨(3386,3388),[69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141]⟩,
  ⟨(3942,3946),[32, 39, 151, 157]⟩,
  ⟨(3946,3950),[81, 85, 120, 130, 139, 143, 144, 145]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2176
