module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1838
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(306, 303), (306, 303), (233, 236), (311, 309), (288, 288), (311, 309), (281, 283), (281, 283), (311, 309), (227, 226), (227, 226), (272, 272), (281, 283), (311, 309), (288, 288), (288, 288), (281, 283), (281, 283), (281, 283), (272, 272), (272, 272)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1106,1110),[1, 13, 15]⟩,
  ⟨(1182,1188),[43]⟩,
  ⟨(1194,1198),[28, 146]⟩,
  ⟨(1636,1638),[90]⟩,
  ⟨(1639,1640),[6, 14]⟩,
  ⟨(1668,1676),[11, 17, 27]⟩,
  ⟨(1686,1698),[25]⟩,
  ⟨(1800,1810),[65, 109]⟩,
  ⟨(1812,1820),[131]⟩,
  ⟨(1842,1856),[87]⟩,
  ⟨(2180,2182),[96, 102, 106]⟩,
  ⟨(2183,2184),[0, 2, 4, 5, 8, 16]⟩,
  ⟨(2200,2202),[105]⟩,
  ⟨(2201,2206),[10, 18]⟩,
  ⟨(2212,2214),[46, 68, 112]⟩,
  ⟨(2215,2216),[36, 49, 55, 77, 115, 150]⟩,
  ⟨(2242,2250),[3]⟩,
  ⟨(2258,2261),[93, 99]⟩,
  ⟨(2744,2746),[94, 104]⟩,
  ⟨(2745,2750),[12, 20, 24, 26]⟩,
  ⟨(2756,2758),[52, 58, 62, 74, 80, 84, 118, 124, 128]⟩,
  ⟨(2759,2760),[29, 30, 37, 44, 45, 47, 48, 51, 56, 66, 67, 78, 113, 114, 117, 148, 149, 152]⟩,
  ⟨(2776,2778),[61, 83, 127]⟩,
  ⟨(2777,2782),[34, 53, 57, 75, 123, 154]⟩,
  ⟨(2786,2794),[9, 19, 23]⟩,
  ⟨(2802,2805),[88, 89, 91, 92, 95, 100]⟩,
  ⟨(2808,2812),[22]⟩,
  ⟨(2818,2826),[31, 147]⟩,
  ⟨(2823,2824),[97, 101]⟩,
  ⟨(2834,2837),[71, 121, 136, 140]⟩,
  ⟨(3320,3322),[50, 60, 72, 82, 116, 126]⟩,
  ⟨(3321,3326),[35, 42, 54, 59, 63, 64, 76, 86, 125, 129, 156, 160]⟩,
  ⟨(3352,3356),[7, 21]⟩,
  ⟨(3362,3370),[33, 38, 41, 153, 155, 159]⟩,
  ⟨(3367,3368),[98, 103, 107, 108]⟩,
  ⟨(3378,3381),[69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141]⟩,
  ⟨(3384,3388),[40, 158]⟩,
  ⟨(3399,3400),[79, 119, 138, 142]⟩,
  ⟨(3928,3932),[32, 39, 151, 157]⟩,
  ⟨(3943,3944),[81, 85, 120, 130, 139, 143, 144, 145]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1838
