module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2251
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 301), (304, 301), (238, 238), (304, 301), (284, 284), (304, 301), (272, 274), (272, 274), (304, 301), (238, 238), (238, 238), (296, 296), (272, 274), (304, 301), (284, 284), (284, 284), (272, 274), (272, 274), (272, 274), (296, 296), (296, 296)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1140),[1, 13, 15]⟩,
  ⟨(1170,1176),[28, 43, 146]⟩,
  ⟨(1626,1628),[6, 14, 90]⟩,
  ⟨(1632,1644),[25]⟩,
  ⟨(1680,1688),[11, 17, 27]⟩,
  ⟨(1772,1784),[65, 109, 131]⟩,
  ⟨(1806,1824),[87]⟩,
  ⟨(2172,2174),[10, 18, 105]⟩,
  ⟨(2194,2196),[36, 46, 49, 55, 68, 77, 112, 115, 150]⟩,
  ⟨(2218,2220),[0, 2, 4, 5, 8, 16, 96, 102, 106]⟩,
  ⟨(2228,2236),[3, 93, 99]⟩,
  ⟨(2740,2742),[34, 53, 57, 61, 75, 83, 123, 127, 154]⟩,
  ⟨(2764,2766),[12, 20, 24, 26, 94, 104]⟩,
  ⟨(2776,2780),[22, 97, 101]⟩,
  ⟨(2786,2788),[29, 30, 37, 44, 45, 47, 48, 51, 52, 56, 58, 62, 66, 67, 74, 78, 80, 84, 113, 114, 117, 118, 124, 128, 148, 149, 152]⟩,
  ⟨(2796,2804),[31, 71, 121, 136, 140, 147]⟩,
  ⟨(2820,2828),[9, 19, 23, 88, 89, 91, 92, 95, 100]⟩,
  ⟨(3332,3334),[35, 42, 50, 54, 59, 60, 63, 64, 72, 76, 82, 86, 116, 125, 126, 129, 156, 160]⟩,
  ⟨(3344,3348),[40, 79, 119, 138, 142, 158]⟩,
  ⟨(3368,3372),[7, 21, 98, 103, 107, 108]⟩,
  ⟨(3388,3396),[33, 38, 41, 69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141, 153, 155, 159]⟩,
  ⟨(3936,3940),[32, 39, 81, 85, 120, 130, 139, 143, 144, 145, 151, 157]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2251
