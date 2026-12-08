module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2151
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 295), (299, 296), (298, 295), (298, 295), (299, 296), (298, 295), (298, 295), (298, 295), (305, 312), (299, 296), (298, 295), (298, 295), (291, 279), (299, 296), (298, 295), (298, 295), (305, 312), (299, 297), (298, 295), (298, 295), (290, 278)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1476,1491),[57]⟩,
  ⟨(1477,1492),[3, 29, 159]⟩,
  ⟨(1478,1491),[51, 115]⟩,
  ⟨(1738,1774),[30, 158]⟩,
  ⟨(1770,1788),[35]⟩,
  ⟨(1771,1789),[107]⟩,
  ⟨(1772,1790),[1]⟩,
  ⟨(1773,1789),[26]⟩,
  ⟨(1774,1790),[7]⟩,
  ⟨(1802,1804),[77]⟩,
  ⟨(1803,1805),[14]⟩,
  ⟨(2033,2072),[0, 2, 34]⟩,
  ⟨(2034,2073),[108]⟩,
  ⟨(2066,2087),[59]⟩,
  ⟨(2067,2086),[8]⟩,
  ⟨(2067,2088),[5, 31, 157]⟩,
  ⟨(2068,2087),[22, 27, 64, 180]⟩,
  ⟨(2069,2088),[37]⟩,
  ⟨(2100,2101),[17, 19, 44]⟩,
  ⟨(2101,2102),[123]⟩,
  ⟨(2328,2370),[187]⟩,
  ⟨(2329,2371),[135]⟩,
  ⟨(2361,2385),[62, 84]⟩,
  ⟨(2362,2384),[146]⟩,
  ⟨(2362,2386),[33, 162, 181]⟩,
  ⟨(2363,2385),[67]⟩,
  ⟨(2363,2387),[109]⟩,
  ⟨(2364,2386),[165]⟩,
  ⟨(2365,2387),[21, 54]⟩,
  ⟨(2394,2398),[97]⟩,
  ⟨(2396,2400),[119]⟩,
  ⟨(2625,2670),[182, 183]⟩,
  ⟨(2656,2683),[88]⟩,
  ⟨(2657,2684),[184]⟩,
  ⟨(2658,2683),[95, 202]⟩,
  ⟨(2658,2685),[111, 134]⟩,
  ⟨(2659,2684),[10, 128]⟩,
  ⟨(2660,2685),[25, 141]⟩,
  ⟨(2691,2698),[71, 73]⟩,
  ⟨(2917,2965),[58]⟩,
  ⟨(2918,2966),[6]⟩,
  ⟨(2919,2967),[60]⟩,
  ⟨(2920,2968),[4, 32, 160]⟩,
  ⟨(2951,2979),[45]⟩,
  ⟨(2952,2980),[126]⟩,
  ⟨(2953,2981),[18, 28, 52, 53, 65]⟩,
  ⟨(2953,2983),[85, 138]⟩,
  ⟨(2954,2982),[9, 11, 38, 41, 43, 82, 132, 133, 151, 166]⟩,
  ⟨(2954,2984),[161]⟩,
  ⟨(2955,2983),[23, 55, 90, 92, 114, 116, 143, 175, 176, 177]⟩,
  ⟨(2985,2995),[50, 172]⟩,
  ⟨(2986,2996),[75]⟩,
  ⟨(2987,2997),[16, 48, 171]⟩,
  ⟨(3213,3264),[36]⟩,
  ⟨(3214,3265),[86, 110, 139, 140]⟩,
  ⟨(3215,3266),[163]⟩,
  ⟨(3246,3279),[87]⟩,
  ⟨(3247,3278),[76, 83, 100]⟩,
  ⟨(3247,3280),[186]⟩,
  ⟨(3248,3279),[15, 49, 56, 70, 91, 173, 196]⟩,
  ⟨(3248,3281),[112, 136]⟩,
  ⟨(3249,3280),[12, 42, 78, 105, 120, 148, 164, 168, 189]⟩,
  ⟨(3250,3281),[24, 66, 174, 178, 206]⟩,
  ⟨(3251,3282),[39, 131]⟩,
  ⟨(3280,3293),[46]⟩,
  ⟨(3281,3294),[101, 125, 145, 147]⟩,
  ⟨(3282,3295),[169]⟩,
  ⟨(3507,3561),[89]⟩,
  ⟨(3509,3563),[113]⟩,
  ⟨(3510,3564),[185]⟩,
  ⟨(3511,3565),[137]⟩,
  ⟨(3541,3575),[20]⟩,
  ⟨(3542,3576),[72]⟩,
  ⟨(3543,3577),[47, 94, 201]⟩,
  ⟨(3544,3578),[13, 40, 80, 81, 124, 194]⟩,
  ⟨(3545,3579),[69, 179, 205]⟩,
  ⟨(3546,3580),[127, 153, 188]⟩,
  ⟨(3575,3591),[195]⟩,
  ⟨(3576,3592),[99, 149]⟩,
  ⟨(3578,3594),[121]⟩,
  ⟨(3804,3861),[61, 63]⟩,
  ⟨(3837,3874),[98, 103]⟩,
  ⟨(3838,3875),[197]⟩,
  ⟨(3839,3876),[104, 122, 150, 156, 193]⟩,
  ⟨(3840,3877),[68, 93, 118, 203]⟩,
  ⟨(3841,3878),[79, 130, 154, 190, 191]⟩,
  ⟨(3842,3879),[117, 142, 204]⟩,
  ⟨(3872,3891),[198, 200]⟩,
  ⟨(4133,4173),[96]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f7efffffb7ff6fefffdfffffbbffffffbffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4134,4174),[74, 102, 106, 152, 192]⟩,
  ⟨(4135,4175),[144, 170, 199]⟩,
  ⟨(4136,4176),[129, 155, 167]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2151
