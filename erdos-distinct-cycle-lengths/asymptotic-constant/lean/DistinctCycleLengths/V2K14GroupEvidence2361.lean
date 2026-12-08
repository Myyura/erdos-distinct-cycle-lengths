module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2361
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 305), (308, 305), (232, 235), (288, 288), (312, 310), (288, 288), (280, 282), (280, 282), (312, 310), (228, 227), (280, 282), (272, 272), (280, 282), (288, 288), (312, 310), (228, 227), (312, 310), (280, 282), (280, 282), (272, 272), (272, 272)]
def word : Nat → Nat := fun i => (masks1_123[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1108),[1, 6, 8]⟩,
  ⟨(1186,1192),[94]⟩,
  ⟨(1196,1200),[138]⟩,
  ⟨(1484,1488),[102]⟩,
  ⟨(1518,1528),[14]⟩,
  ⟨(1528,1536),[58]⟩,
  ⟨(1638,1640),[87]⟩,
  ⟨(1640,1641),[3]⟩,
  ⟨(1664,1672),[4, 10, 12]⟩,
  ⟨(1680,1692),[11]⟩,
  ⟨(1806,1816),[50]⟩,
  ⟨(1926,1928),[29]⟩,
  ⟨(1928,1929),[17, 22, 66, 110]⟩,
  ⟨(2138,2152),[139]⟩,
  ⟨(2182,2184),[81, 86, 93]⟩,
  ⟨(2184,2185),[0, 2, 5]⟩,
  ⟨(2200,2202),[84]⟩,
  ⟨(2200,2205),[7]⟩,
  ⟨(2214,2216),[131]⟩,
  ⟨(2216,2217),[97]⟩,
  ⟨(2261,2264),[80]⟩,
  ⟨(2470,2472),[23, 28, 35]⟩,
  ⟨(2472,2473),[15, 16, 18, 24, 30, 31, 68, 74, 75, 112, 118, 119]⟩,
  ⟨(2488,2490),[26]⟩,
  ⟨(2488,2493),[19, 32, 76, 120]⟩,
  ⟨(2502,2504),[154]⟩,
  ⟨(2504,2505),[105, 147]⟩,
  ⟨(2536,2544),[73, 117]⟩,
  ⟨(2549,2552),[61, 142]⟩,
  ⟨(2744,2746),[83, 91]⟩,
  ⟨(2744,2749),[9, 13]⟩,
  ⟨(2758,2760),[125, 130, 137]⟩,
  ⟨(2760,2761),[95, 96, 98]⟩,
  ⟨(2776,2778),[128]⟩,
  ⟨(2776,2781),[99]⟩,
  ⟨(2805,2808),[82, 88, 89]⟩,
  ⟨(2824,2825),[90]⟩,
  ⟨(2824,2832),[43]⟩,
  ⟨(2837,2840),[36, 53, 124, 161]⟩,
  ⟨(3032,3034),[25, 33]⟩,
  ⟨(3032,3037),[20, 21, 27, 34, 71, 78, 115, 122]⟩,
  ⟨(3046,3048),[148, 153, 160]⟩,
  ⟨(3048,3049),[103, 104, 106, 149, 155, 156]⟩,
  ⟨(3064,3066),[151]⟩,
  ⟨(3064,3069),[107, 157]⟩,
  ⟨(3080,3088),[67, 72, 79, 111, 116, 123]⟩,
  ⟨(3093,3096),[59, 60, 62, 140, 141, 143]⟩,
  ⟨(3100,3104),[70, 114]⟩,
  ⟨(3112,3113),[63, 144]⟩,
  ⟨(3320,3322),[127, 135]⟩,
  ⟨(3320,3325),[100, 101]⟩,
  ⟨(3368,3369),[85, 92]⟩,
  ⟨(3368,3376),[37, 42, 49]⟩,
  ⟨(3381,3384),[38, 44, 45, 51, 52, 54, 126, 132, 133, 162, 164, 165]⟩,
  ⟨(3388,3392),[40]⟩,
  ⟨(3400,3401),[46, 55, 134, 166]⟩,
  ⟨(3608,3610),[150, 158]⟩,
  ⟨(3608,3613),[108, 109, 152, 159]⟩,
  ⟨(3644,3648),[69, 77, 113, 121]⟩,
  ⟨(3656,3657),[64, 65, 145, 146]⟩,
  ⟨(3932,3936),[39, 47]⟩,
  ⟨(3944,3945),[41, 48, 56, 57, 129, 136, 163, 167]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 168 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 168 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2361
