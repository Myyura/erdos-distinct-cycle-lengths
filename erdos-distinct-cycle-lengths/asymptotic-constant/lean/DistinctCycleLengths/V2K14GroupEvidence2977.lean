module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2977
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(310, 308), (237, 238), (310, 308), (254, 255), (310, 308), (282, 284), (282, 284), (272, 272), (310, 308), (217, 218), (282, 284), (272, 272), (282, 284), (310, 308), (272, 272), (310, 308), (255, 255), (282, 284), (282, 284), (272, 272), (272, 272)]
def word : Nat → Nat := fun i => (masks1_94[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1112),[1, 6, 8]⟩,
  ⟨(1160,1164),[72]⟩,
  ⟨(1179,1184),[28, 87]⟩,
  ⟨(1618,1621),[139]⟩,
  ⟨(1638,1640),[3]⟩,
  ⟨(1638,1641),[14]⟩,
  ⟨(1672,1680),[4, 10, 12]⟩,
  ⟨(1692,1704),[11]⟩,
  ⟨(1723,1728),[50, 146]⟩,
  ⟨(1776,1784),[124]⟩,
  ⟨(1848,1860),[102]⟩,
  ⟨(2162,2165),[133, 138, 145]⟩,
  ⟨(2182,2184),[0, 2, 5, 43, 65, 127]⟩,
  ⟨(2182,2185),[16, 22, 23]⟩,
  ⟨(2182,2189),[136]⟩,
  ⟨(2202,2203),[31, 90]⟩,
  ⟨(2202,2204),[36, 58]⟩,
  ⟨(2202,2208),[7]⟩,
  ⟨(2202,2209),[24]⟩,
  ⟨(2237,2238),[21, 117]⟩,
  ⟨(2256,2258),[105]⟩,
  ⟨(2257,2258),[73, 132]⟩,
  ⟨(2726,2728),[37, 42, 49, 59, 64, 71, 125, 126, 128]⟩,
  ⟨(2726,2733),[135, 143]⟩,
  ⟨(2746,2747),[29, 30, 32, 53, 88, 89, 91, 149]⟩,
  ⟨(2746,2748),[38, 44, 45, 60, 66, 67]⟩,
  ⟨(2746,2752),[9, 13, 40, 62, 129]⟩,
  ⟨(2746,2753),[19, 26]⟩,
  ⟨(2766,2771),[33, 92]⟩,
  ⟨(2766,2772),[46, 68]⟩,
  ⟨(2781,2782),[15, 20, 27, 111, 116, 123]⟩,
  ⟨(2800,2802),[99, 103, 104, 106]⟩,
  ⟨(2801,2802),[75, 81, 82, 134, 140, 141]⟩,
  ⟨(2802,2805),[18, 114]⟩,
  ⟨(2820,2822),[154]⟩,
  ⟨(2822,2824),[107]⟩,
  ⟨(2822,2825),[83, 142]⟩,
  ⟨(2853,2858),[80]⟩,
  ⟨(2873,2878),[110]⟩,
  ⟨(3290,3291),[51, 52, 54, 147, 148, 150]⟩,
  ⟨(3290,3296),[39, 47, 61, 69, 130, 131]⟩,
  ⟨(3310,3315),[34, 35, 55, 93, 94, 151]⟩,
  ⟨(3310,3316),[41, 48, 63, 70]⟩,
  ⟨(3344,3346),[95, 98, 101]⟩,
  ⟨(3346,3349),[17, 25, 113, 121]⟩,
  ⟨(3364,3366),[155, 157, 158]⟩,
  ⟨(3366,3368),[97, 108, 109]⟩,
  ⟨(3366,3369),[78, 85, 137, 144]⟩,
  ⟨(3386,3388),[159]⟩,
  ⟨(3397,3402),[74, 79, 86]⟩,
  ⟨(3417,3422),[112, 118, 119]⟩,
  ⟨(3421,3422),[77]⟩,
  ⟨(3441,3442),[120]⟩,
  ⟨(3854,3859),[56, 57, 152, 153]⟩,
  ⟨(3910,3912),[96, 100]⟩,
  ⟨(3930,3932),[156, 160]⟩,
  ⟨(3965,3966),[76, 84]⟩,
  ⟨(3985,3986),[115, 122]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2977
