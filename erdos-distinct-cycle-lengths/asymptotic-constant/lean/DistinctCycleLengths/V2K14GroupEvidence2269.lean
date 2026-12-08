module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2269
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (285, 286), (284, 285), (284, 285), (284, 285), (275, 277), (284, 285), (284, 285), (286, 286), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285)]
def word : Nat → Nat := fun i => (masks1_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1140),[13, 14, 22]⟩,
  ⟨(1411,1417),[93]⟩,
  ⟨(1412,1418),[23]⟩,
  ⟨(1420,1425),[3]⟩,
  ⟨(1421,1426),[91]⟩,
  ⟨(1422,1426),[43, 65]⟩,
  ⟨(1979,1987),[101, 105]⟩,
  ⟨(1980,1988),[0, 35]⟩,
  ⟨(1988,1995),[9, 26]⟩,
  ⟨(1989,1996),[103, 115]⟩,
  ⟨(1990,1996),[51, 57, 64, 71]⟩,
  ⟨(2263,2272),[92, 116]⟩,
  ⟨(2264,2273),[1, 4, 8, 15, 27, 31]⟩,
  ⟨(2265,2273),[143, 147, 155, 157]⟩,
  ⟨(2272,2280),[6, 18]⟩,
  ⟨(2273,2281),[117, 125]⟩,
  ⟨(2274,2281),[47, 60, 68, 74]⟩,
  ⟨(2275,2282),[139, 151, 161, 169]⟩,
  ⟨(2547,2557),[95, 99, 113]⟩,
  ⟨(2548,2558),[12]⟩,
  ⟨(2549,2558),[140, 152]⟩,
  ⟨(2550,2559),[48, 52, 59, 82]⟩,
  ⟨(2556,2565),[2, 10, 16, 20, 25, 32, 33, 37, 41]⟩,
  ⟨(2557,2566),[97, 121, 127]⟩,
  ⟨(2558,2566),[50, 81]⟩,
  ⟨(2559,2567),[163, 173]⟩,
  ⟨(2831,2842),[98, 102, 104, 126, 128]⟩,
  ⟨(2832,2843),[11, 21, 24, 36]⟩,
  ⟨(2833,2843),[153]⟩,
  ⟨(2834,2844),[44, 86]⟩,
  ⟨(2840,2850),[5, 17, 30, 40]⟩,
  ⟨(2841,2851),[94, 100, 118, 129, 137]⟩,
  ⟨(2842,2851),[46, 53, 54, 61, 78, 83, 84, 89]⟩,
  ⟨(2843,2852),[145]⟩,
  ⟨(3115,3127),[107, 111, 119, 123]⟩,
  ⟨(3117,3128),[150, 160, 162, 170]⟩,
  ⟨(3118,3129),[45, 62, 66, 69, 72, 75, 77, 90]⟩,
  ⟨(3125,3136),[96, 109, 120, 133]⟩,
  ⟨(3127,3137),[142, 154, 167, 175]⟩,
  ⟨(3399,3412),[110, 114, 122, 138]⟩,
  ⟨(3400,3413),[34, 42]⟩,
  ⟨(3401,3413),[159, 171]⟩,
  ⟨(3402,3414),[56, 58, 63, 76]⟩,
  ⟨(3408,3420),[29, 39]⟩,
  ⟨(3409,3421),[106, 112, 124, 130]⟩,
  ⟨(3410,3421),[67, 73, 79, 88]⟩,
  ⟨(3411,3422),[144, 165]⟩,
  ⟨(3683,3697),[131, 135]⟩,
  ⟨(3684,3698),[7, 19, 28, 38]⟩,
  ⟨(3685,3698),[146, 156, 166, 168, 174, 178]⟩,
  ⟨(3686,3699),[55, 80, 85, 87]⟩,
  ⟨(3693,3706),[108, 132]⟩,
  ⟨(3695,3707),[141, 148, 149, 158, 172, 176]⟩,
  ⟨(3967,3982),[134]⟩,
  ⟨(3969,3983),[177]⟩,
  ⟨(3970,3984),[49, 70]⟩,
  ⟨(3977,3991),[136]⟩,
  ⟨(3979,3992),[164]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7ffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 179 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7ffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 179 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2269
