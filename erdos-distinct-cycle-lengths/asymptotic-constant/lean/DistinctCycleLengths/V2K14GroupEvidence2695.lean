module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2695
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 291), (270, 273), (270, 273), (270, 273), (270, 273), (270, 273), (270, 273), (295, 291), (270, 273), (295, 291), (270, 273), (270, 273), (295, 291), (295, 291), (295, 291), (270, 273), (270, 273), (270, 273), (295, 291), (270, 273), (270, 273)]
def word : Nat → Nat := fun i => (masks1_111[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1130),[0, 5, 11, 100, 148]⟩,
  ⟨(1670,1674),[6, 9, 14, 26, 52, 61, 73, 109, 121]⟩,
  ⟨(1890,1911),[17, 31]⟩,
  ⟨(1940,1947),[1, 2, 3, 7, 88, 92, 93, 99]⟩,
  ⟨(2210,2220),[10, 15, 35, 62, 82, 110, 130]⟩,
  ⟨(2256,2260),[85, 149, 161]⟩,
  ⟨(2480,2493),[16, 18, 19, 21, 22, 25, 27, 28, 29, 32, 36, 37, 64, 78, 101, 102, 103, 105, 112, 126, 136, 140, 141, 147, 152, 166]⟩,
  ⟨(2529,2530),[4, 8, 12, 13, 87, 89, 90, 98]⟩,
  ⟨(2750,2766),[20, 33, 38, 67, 80, 115, 128]⟩,
  ⟨(2800,2802),[86, 96, 133, 150, 170, 173]⟩,
  ⟨(3020,3039),[41, 45, 46, 51, 53, 54, 55, 57]⟩,
  ⟨(3070,3075),[24, 30, 63, 65, 66, 68, 69, 72, 74, 75, 76, 79, 83, 84, 104, 106, 107, 108, 111, 113, 114, 116, 117, 120, 122, 123, 124, 127, 131, 132, 135, 137, 138, 146, 151, 153, 154, 156, 157, 160, 162, 163, 164, 167, 171, 172]⟩,
  ⟨(3290,3312),[23, 34, 39, 48, 70, 81, 95, 118, 129]⟩,
  ⟨(3340,3348),[91, 94, 97, 134, 144, 155, 168, 174, 178]⟩,
  ⟨(3610,3621),[40, 42, 43, 50, 56, 58, 59, 60]⟩,
  ⟨(3657,3660),[71, 77, 119, 125, 159, 165]⟩,
  ⟨(3830,3858),[44, 47, 49, 143, 177]⟩,
  ⟨(3880,3894),[139, 142, 145, 158, 169, 175, 176, 179]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 180 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 180 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2695
