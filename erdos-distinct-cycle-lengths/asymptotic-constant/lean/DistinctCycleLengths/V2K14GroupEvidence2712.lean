module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2712
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 301), (271, 270), (304, 301), (284, 284), (294, 292), (238, 238), (271, 269), (294, 293), (272, 274), (272, 274), (272, 274), (238, 238), (296, 296), (304, 301), (304, 301), (284, 284), (272, 274), (272, 274), (272, 274), (296, 296), (296, 296)]
def word : Nat → Nat := fun i => (masks1_134[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1140),[0, 13, 16]⟩,
  ⟨(1164,1173),[87]⟩,
  ⟨(1170,1176),[28, 50]⟩,
  ⟨(1626,1628),[14, 127]⟩,
  ⟨(1631,1632),[35]⟩,
  ⟨(1632,1644),[25]⟩,
  ⟨(1680,1688),[12, 17, 26]⟩,
  ⟨(1732,1741),[109]⟩,
  ⟨(1750,1761),[124, 146]⟩,
  ⟨(1772,1784),[65]⟩,
  ⟨(2172,2173),[3, 31]⟩,
  ⟨(2172,2174),[10, 141]⟩,
  ⟨(2175,2180),[42]⟩,
  ⟨(2188,2193),[51]⟩,
  ⟨(2194,2196),[40, 90]⟩,
  ⟨(2216,2219),[72, 118]⟩,
  ⟨(2218,2220),[1, 2, 15, 128, 132, 133]⟩,
  ⟨(2223,2224),[34, 43, 47]⟩,
  ⟨(2228,2236),[131]⟩,
  ⟨(2234,2239),[7, 154]⟩,
  ⟨(2250,2259),[55, 99]⟩,
  ⟨(2717,2720),[21, 45]⟩,
  ⟨(2736,2737),[61]⟩,
  ⟨(2740,2742),[38, 104]⟩,
  ⟨(2756,2761),[68]⟩,
  ⟨(2763,2764),[79, 116]⟩,
  ⟨(2764,2765),[4, 8, 9, 32, 36, 37]⟩,
  ⟨(2764,2766),[11, 27, 140, 142]⟩,
  ⟨(2767,2772),[33, 48]⟩,
  ⟨(2776,2780),[138]⟩,
  ⟨(2780,2785),[52, 56, 57]⟩,
  ⟨(2782,2783),[18, 152]⟩,
  ⟨(2786,2788),[29, 30, 41, 91, 95, 96]⟩,
  ⟨(2796,2804),[77, 94, 112, 151]⟩,
  ⟨(2798,2803),[58, 97]⟩,
  ⟨(2808,2811),[71, 80, 84, 110, 111, 119]⟩,
  ⟨(2820,2828),[130, 139, 143]⟩,
  ⟨(2826,2831),[6, 19, 23, 147, 148, 155]⟩,
  ⟨(2836,2847),[136]⟩,
  ⟨(2842,2851),[54, 59, 63, 88, 89, 100]⟩,
  ⟨(3304,3305),[82]⟩,
  ⟨(3309,3312),[20, 22, 44, 46]⟩,
  ⟨(3328,3329),[60, 62]⟩,
  ⟨(3332,3334),[39, 49, 103, 105]⟩,
  ⟨(3344,3348),[75, 101, 121, 156]⟩,
  ⟨(3348,3353),[69, 73, 74]⟩,
  ⟨(3355,3356),[70, 85, 117, 123]⟩,
  ⟨(3368,3372),[129, 144]⟩,
  ⟨(3374,3375),[5, 24, 153, 160]⟩,
  ⟨(3384,3391),[134]⟩,
  ⟨(3388,3396),[66, 67, 78, 93, 102, 106, 113, 114, 115, 150, 157, 158]⟩,
  ⟨(3390,3395),[53, 64, 98, 108]⟩,
  ⟨(3428,3439),[125, 126, 137]⟩,
  ⟨(3896,3897),[81, 83]⟩,
  ⟨(3936,3940),[76, 86, 92, 107, 120, 122, 149, 159]⟩,
  ⟨(3976,3983),[135, 145]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2712
