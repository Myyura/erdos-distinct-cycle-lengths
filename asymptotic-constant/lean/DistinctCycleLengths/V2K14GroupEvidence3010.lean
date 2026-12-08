module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3010
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 296), (295, 296), (319, 320), (295, 272), (319, 296), (295, 296), (319, 320), (319, 320), (283, 296), (295, 296), (295, 296), (295, 320), (295, 296), (271, 320), (295, 296), (319, 320), (307, 272), (295, 296)]
def word : Nat → Nat := fun i => (masks1_10[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1432,1511),[2]⟩,
  ⟨(1463,1528),[14, 51]⟩,
  ⟨(1480,1487),[86]⟩,
  ⟨(1480,1511),[9]⟩,
  ⟨(1480,1535),[1]⟩,
  ⟨(1504,1511),[3]⟩,
  ⟨(1511,1552),[60]⟩,
  ⟨(1770,1800),[17]⟩,
  ⟨(1770,1848),[106]⟩,
  ⟨(1776,1794),[0, 7, 83]⟩,
  ⟨(1794,1800),[25]⟩,
  ⟨(1794,1824),[91]⟩,
  ⟨(1794,1848),[18]⟩,
  ⟨(1818,1824),[37, 56]⟩,
  ⟨(1824,1842),[29]⟩,
  ⟨(1842,1872),[57]⟩,
  ⟨(2077,2096),[28]⟩,
  ⟨(2077,2120),[21]⟩,
  ⟨(2077,2168),[69]⟩,
  ⟨(2096,2125),[19, 33]⟩,
  ⟨(2120,2149),[31, 59]⟩,
  ⟨(2125,2144),[4]⟩,
  ⟨(2360,2368),[90]⟩,
  ⟨(2360,2416),[79]⟩,
  ⟨(2368,2408),[8]⟩,
  ⟨(2384,2416),[23, 46]⟩,
  ⟨(2392,2408),[36]⟩,
  ⟨(2392,2432),[6, 62]⟩,
  ⟨(2392,2456),[5]⟩,
  ⟨(2408,2416),[16, 84]⟩,
  ⟨(2408,2440),[52]⟩,
  ⟨(2408,2488),[72]⟩,
  ⟨(2616,2667),[10]⟩,
  ⟨(2643,2712),[68, 102]⟩,
  ⟨(2664,2691),[85, 93]⟩,
  ⟨(2664,2715),[32, 92]⟩,
  ⟨(2667,2712),[15, 44, 76]⟩,
  ⟨(2667,2760),[103]⟩,
  ⟨(2688,2691),[20, 27, 40, 108]⟩,
  ⟨(2688,2715),[11]⟩,
  ⟨(2691,2736),[94, 101]⟩,
  ⟨(2712,2715),[65]⟩,
  ⟨(2712,2763),[39, 58]⟩,
  ⟨(2715,2736),[41, 61, 87]⟩,
  ⟨(2950,2960),[24]⟩,
  ⟨(2974,3008),[71, 105]⟩,
  ⟨(2974,3032),[99, 107]⟩,
  ⟨(2984,2998),[13]⟩,
  ⟨(2984,3022),[35]⟩,
  ⟨(2984,3046),[42]⟩,
  ⟨(2998,3008),[70]⟩,
  ⟨(2998,3032),[26, 100]⟩,
  ⟨(3008,3022),[38, 63]⟩,
  ⟨(3008,3046),[30]⟩,
  ⟨(3022,3032),[48, 89]⟩,
  ⟨(3022,3080),[53, 73, 80]⟩,
  ⟨(3046,3056),[64]⟩,
  ⟨(3281,3304),[22, 45]⟩,
  ⟨(3281,3352),[77, 97]⟩,
  ⟨(3305,3328),[50, 82]⟩,
  ⟨(3328,3329),[12, 34, 49, 55, 66, 75, 88]⟩,
  ⟨(3328,3353),[54]⟩,
  ⟨(3329,3376),[81]⟩,
  ⟨(3353,3376),[74]⟩,
  ⟨(3540,3552),[47]⟩,
  ⟨(3564,3600),[78, 98]⟩,
  ⟨(3576,3588),[67]⟩,
  ⟨(3576,3612),[43, 96]⟩,
  ⟨(3588,3600),[104]⟩,
  ⟨(3624,3636),[95]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 109 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 109 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3010
