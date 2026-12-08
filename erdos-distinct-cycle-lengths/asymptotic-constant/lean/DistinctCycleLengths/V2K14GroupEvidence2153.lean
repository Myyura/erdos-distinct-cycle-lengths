module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2153
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 295), (300, 296), (299, 295), (299, 295), (300, 296), (299, 295), (299, 295), (299, 295), (311, 312), (300, 296), (299, 295), (299, 295), (287, 279), (300, 296), (299, 295), (299, 295), (311, 312), (300, 297), (299, 295), (299, 295), (287, 278)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1476,1496),[57]⟩,
  ⟨(1477,1497),[3, 29, 159]⟩,
  ⟨(1478,1496),[51]⟩,
  ⟨(1478,1497),[115]⟩,
  ⟨(1738,1771),[30, 158]⟩,
  ⟨(1770,1794),[35]⟩,
  ⟨(1771,1795),[107]⟩,
  ⟨(1772,1796),[1]⟩,
  ⟨(1773,1796),[26]⟩,
  ⟨(1774,1796),[7]⟩,
  ⟨(1804,1818),[77]⟩,
  ⟨(1805,1819),[14]⟩,
  ⟨(2033,2070),[0, 2, 34]⟩,
  ⟨(2034,2071),[108]⟩,
  ⟨(2066,2094),[59]⟩,
  ⟨(2067,2094),[8]⟩,
  ⟨(2067,2095),[5, 31, 157]⟩,
  ⟨(2068,2094),[27, 64]⟩,
  ⟨(2068,2095),[22, 180]⟩,
  ⟨(2069,2095),[37]⟩,
  ⟨(2100,2118),[17, 19, 44]⟩,
  ⟨(2101,2119),[123]⟩,
  ⟨(2328,2369),[187]⟩,
  ⟨(2329,2370),[135]⟩,
  ⟨(2361,2393),[62, 84]⟩,
  ⟨(2362,2393),[146]⟩,
  ⟨(2362,2394),[33, 162, 181]⟩,
  ⟨(2363,2394),[67]⟩,
  ⟨(2363,2395),[109]⟩,
  ⟨(2364,2395),[165]⟩,
  ⟨(2365,2395),[21, 54]⟩,
  ⟨(2394,2416),[97]⟩,
  ⟨(2396,2418),[119]⟩,
  ⟨(2625,2670),[182, 183]⟩,
  ⟨(2656,2692),[88]⟩,
  ⟨(2657,2693),[184]⟩,
  ⟨(2658,2692),[95]⟩,
  ⟨(2658,2693),[202]⟩,
  ⟨(2658,2694),[111, 134]⟩,
  ⟨(2659,2694),[10, 128]⟩,
  ⟨(2660,2694),[25, 141]⟩,
  ⟨(2691,2717),[71, 73]⟩,
  ⟨(2917,2966),[58]⟩,
  ⟨(2918,2967),[6]⟩,
  ⟨(2919,2968),[60]⟩,
  ⟨(2920,2969),[4, 32, 160]⟩,
  ⟨(2951,2990),[45]⟩,
  ⟨(2952,2991),[126]⟩,
  ⟨(2953,2992),[18, 28, 52, 53, 65]⟩,
  ⟨(2953,2993),[85, 138]⟩,
  ⟨(2954,2992),[9, 41, 43, 82]⟩,
  ⟨(2954,2993),[11, 38, 132, 133, 151, 166]⟩,
  ⟨(2954,2994),[161]⟩,
  ⟨(2955,2993),[23, 55, 90, 92, 114, 116, 143, 177]⟩,
  ⟨(2955,2994),[175, 176]⟩,
  ⟨(2985,3015),[50, 172]⟩,
  ⟨(2986,3016),[75]⟩,
  ⟨(2987,3017),[16, 48, 171]⟩,
  ⟨(3213,3266),[36]⟩,
  ⟨(3214,3267),[86, 110, 139, 140]⟩,
  ⟨(3215,3268),[163]⟩,
  ⟨(3246,3290),[87]⟩,
  ⟨(3247,3290),[76, 83, 100]⟩,
  ⟨(3247,3291),[186]⟩,
  ⟨(3248,3291),[15, 49, 56, 70, 91, 173, 196]⟩,
  ⟨(3248,3292),[112, 136]⟩,
  ⟨(3249,3291),[12, 78, 105, 164]⟩,
  ⟨(3249,3292),[42, 120, 148, 168, 189]⟩,
  ⟨(3250,3292),[66, 174, 206]⟩,
  ⟨(3250,3293),[24, 178]⟩,
  ⟨(3251,3293),[39, 131]⟩,
  ⟨(3280,3314),[46]⟩,
  ⟨(3281,3315),[101, 125, 145, 147]⟩,
  ⟨(3282,3316),[169]⟩,
  ⟨(3507,3564),[89]⟩,
  ⟨(3509,3566),[113]⟩,
  ⟨(3510,3567),[185]⟩,
  ⟨(3511,3568),[137]⟩,
  ⟨(3541,3588),[20]⟩,
  ⟨(3542,3589),[72]⟩,
  ⟨(3543,3590),[47, 94, 201]⟩,
  ⟨(3544,3590),[81]⟩,
  ⟨(3544,3591),[13, 40, 80, 124, 194]⟩,
  ⟨(3545,3591),[69, 179]⟩,
  ⟨(3545,3592),[205]⟩,
  ⟨(3546,3592),[127, 153, 188]⟩,
  ⟨(3575,3613),[195]⟩,
  ⟨(3576,3614),[99, 149]⟩,
  ⟨(3578,3616),[121]⟩,
  ⟨(3804,3865),[61, 63]⟩,
  ⟨(3837,3888),[98, 103]⟩,
  ⟨(3838,3889),[197]⟩,
  ⟨(3839,3889),[193]⟩,
  ⟨(3839,3890),[104, 122, 150, 156]⟩,
  ⟨(3840,3890),[93, 118]⟩,
  ⟨(3840,3891),[68, 203]⟩,
  ⟨(3841,3891),[79, 191]⟩,
  ⟨(3841,3892),[130, 154, 190]⟩,
  ⟨(3842,3892),[117, 142, 204]⟩,
  ⟨(3872,3914),[198, 200]⟩,
  ⟨(4133,4188),[96]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f7efffffb7ff6fefffdfffffbbffffffbffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4134,4189),[74, 102, 106, 152, 192]⟩,
  ⟨(4135,4189),[144]⟩,
  ⟨(4135,4190),[170, 199]⟩,
  ⟨(4136,4190),[129, 155, 167]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2153
