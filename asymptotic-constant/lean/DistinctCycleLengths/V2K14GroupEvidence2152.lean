module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2152
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 298), (297, 299), (296, 298), (296, 298), (297, 299), (296, 298), (296, 298), (296, 298), (296, 308), (297, 299), (296, 298), (296, 298), (296, 289), (297, 299), (296, 298), (296, 298), (296, 308), (297, 300), (296, 298), (296, 298), (296, 288)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1481,1491),[57]⟩,
  ⟨(1481,1493),[51]⟩,
  ⟨(1482,1492),[3, 29, 159]⟩,
  ⟨(1482,1493),[115]⟩,
  ⟨(1770,1777),[30, 158]⟩,
  ⟨(1776,1788),[35]⟩,
  ⟨(1776,1808),[77]⟩,
  ⟨(1777,1789),[107]⟩,
  ⟨(1777,1809),[14]⟩,
  ⟨(1778,1790),[1]⟩,
  ⟨(1778,1791),[26]⟩,
  ⟨(1778,1792),[7]⟩,
  ⟨(2068,2073),[0, 2, 34]⟩,
  ⟨(2069,2074),[108]⟩,
  ⟨(2073,2087),[59]⟩,
  ⟨(2073,2088),[8]⟩,
  ⟨(2073,2089),[27, 64]⟩,
  ⟨(2073,2107),[17, 19, 44]⟩,
  ⟨(2074,2088),[5, 31, 157]⟩,
  ⟨(2074,2089),[22, 180]⟩,
  ⟨(2074,2090),[37]⟩,
  ⟨(2074,2108),[123]⟩,
  ⟨(2366,2369),[187]⟩,
  ⟨(2367,2370),[135]⟩,
  ⟨(2368,2404),[97]⟩,
  ⟨(2369,2385),[62, 84]⟩,
  ⟨(2369,2386),[146]⟩,
  ⟨(2370,2386),[33, 162, 181]⟩,
  ⟨(2370,2387),[67]⟩,
  ⟨(2370,2406),[119]⟩,
  ⟨(2371,2387),[109]⟩,
  ⟨(2371,2388),[165]⟩,
  ⟨(2371,2389),[21, 54]⟩,
  ⟨(2665,2683),[88]⟩,
  ⟨(2665,2685),[95]⟩,
  ⟨(2666,2667),[182, 183]⟩,
  ⟨(2666,2684),[184]⟩,
  ⟨(2666,2685),[202]⟩,
  ⟨(2666,2704),[71, 73]⟩,
  ⟨(2667,2685),[111, 134]⟩,
  ⟨(2667,2686),[10, 128]⟩,
  ⟨(2667,2687),[25, 141]⟩,
  ⟨(2960,2961),[58]⟩,
  ⟨(2960,2981),[45]⟩,
  ⟨(2961,2962),[6]⟩,
  ⟨(2961,2982),[126]⟩,
  ⟨(2961,3001),[50, 172]⟩,
  ⟨(2962,2963),[60]⟩,
  ⟨(2962,2983),[18, 28, 52, 53, 65]⟩,
  ⟨(2962,2984),[9, 41, 43, 82]⟩,
  ⟨(2962,3002),[75]⟩,
  ⟨(2963,2964),[4, 32, 160]⟩,
  ⟨(2963,2983),[85, 138]⟩,
  ⟨(2963,2984),[11, 38, 132, 133, 151, 166]⟩,
  ⟨(2963,2985),[23, 55, 90, 92, 114, 116, 143, 177]⟩,
  ⟨(2963,3003),[16, 48, 171]⟩,
  ⟨(2964,2984),[161]⟩,
  ⟨(2964,2985),[175, 176]⟩,
  ⟨(3257,3260),[36]⟩,
  ⟨(3257,3279),[87]⟩,
  ⟨(3257,3280),[76, 83, 100]⟩,
  ⟨(3257,3299),[46]⟩,
  ⟨(3258,3261),[86, 110, 139, 140]⟩,
  ⟨(3258,3280),[186]⟩,
  ⟨(3258,3281),[15, 49, 56, 70, 91, 173, 196]⟩,
  ⟨(3258,3282),[12, 78, 105, 164]⟩,
  ⟨(3258,3300),[101, 125, 145, 147]⟩,
  ⟨(3259,3262),[163]⟩,
  ⟨(3259,3281),[112, 136]⟩,
  ⟨(3259,3282),[42, 120, 148, 168, 189]⟩,
  ⟨(3259,3283),[66, 174, 206]⟩,
  ⟨(3259,3301),[169]⟩,
  ⟨(3260,3283),[24, 178]⟩,
  ⟨(3260,3284),[39, 131]⟩,
  ⟨(3552,3557),[89]⟩,
  ⟨(3552,3577),[20]⟩,
  ⟨(3553,3578),[72]⟩,
  ⟨(3553,3597),[195]⟩,
  ⟨(3554,3559),[113]⟩,
  ⟨(3554,3579),[47, 94, 201]⟩,
  ⟨(3554,3580),[81]⟩,
  ⟨(3554,3598),[99, 149]⟩,
  ⟨(3555,3560),[185]⟩,
  ⟨(3555,3580),[13, 40, 80, 124, 194]⟩,
  ⟨(3555,3581),[69, 179]⟩,
  ⟨(3556,3561),[137]⟩,
  ⟨(3556,3581),[205]⟩,
  ⟨(3556,3582),[127, 153, 188]⟩,
  ⟨(3556,3600),[121]⟩,
  ⟨(3849,3876),[98, 103]⟩,
  ⟨(3850,3857),[61, 63]⟩,
  ⟨(3850,3877),[197]⟩,
  ⟨(3850,3878),[193]⟩,
  ⟨(3851,3878),[104, 122, 150, 156]⟩,
  ⟨(3851,3879),[93, 118]⟩,
  ⟨(3851,3897),[198, 200]⟩,
  ⟨(3852,3879),[68, 203]⟩,
  ⟨(3852,3880),[79, 191]⟩,
  ⟨(3853,3880),[130, 154, 190]⟩,
  ⟨(3853,3881),[117, 142, 204]⟩,
  ⟨(4146,4175),[96]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f7efffffb7ff6fefffdfffffbbffffffbffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4147,4176),[74, 102, 106, 152, 192]⟩,
  ⟨(4147,4177),[144]⟩,
  ⟨(4148,4177),[170, 199]⟩,
  ⟨(4148,4178),[129, 155, 167]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7f7efffffb7ff6fefffdfffffbbffffffbffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 207 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2152
