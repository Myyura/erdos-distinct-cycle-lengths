module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2818
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 277), (289, 292), (289, 292), (289, 292), (289, 292), (289, 292), (281, 277), (289, 292), (281, 277), (289, 292), (289, 292), (289, 292), (289, 292), (289, 292), (281, 277), (289, 292), (281, 277), (289, 292), (289, 292), (281, 277), (281, 277)]
def word : Nat → Nat := fun i => (masks1_91[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1138,1140),[0, 2, 27, 76, 139]⟩,
  ⟨(1718,1722),[1, 26, 28, 42, 52, 91, 105, 115, 168]⟩,
  ⟨(1726,1737),[3, 7]⟩,
  ⟨(2276,2280),[14, 66, 154]⟩,
  ⟨(2288,2291),[4, 5, 6, 8, 9, 10, 17, 18, 19, 21, 22, 23]⟩,
  ⟨(2296,2306),[25, 29, 41, 53, 92, 104, 167]⟩,
  ⟨(2304,2321),[31, 32, 33, 47, 77, 98, 99, 100, 106, 140]⟩,
  ⟨(2845,2850),[20, 24]⟩,
  ⟨(2858,2860),[12, 15, 65, 84, 147, 155]⟩,
  ⟨(2866,2875),[34, 35, 36, 37, 43, 48, 49, 50, 55, 56, 57, 59, 60, 61, 67, 71, 78, 79, 80, 87, 88, 89, 94, 95, 96, 101, 107, 108, 109, 110, 141, 142, 143, 150, 151, 152, 157, 158, 159, 161, 162, 163, 169, 173]⟩,
  ⟨(2874,2890),[30, 40, 54, 93, 103, 128, 166]⟩,
  ⟨(2882,2905),[116, 120]⟩,
  ⟨(3428,3429),[38, 44, 45, 46, 58, 62, 68, 69, 70, 72, 73, 74, 90, 97, 111, 112, 113, 153, 160, 164, 170, 171, 172, 174, 175, 176]⟩,
  ⟨(3436,3444),[11, 13, 16, 64, 82, 85, 145, 148, 156]⟩,
  ⟨(3444,3459),[117, 118, 119, 121, 122, 123, 131, 132, 133, 135, 136, 137]⟩,
  ⟨(3452,3474),[39, 51, 75, 102, 114, 126, 129, 165]⟩,
  ⟨(4006,4013),[134, 138]⟩,
  ⟨(4014,4028),[63, 81, 83, 86, 144, 146, 149, 177]⟩,
  ⟨(4030,4058),[125, 127, 130]⟩,
  ⟨(4046,4088),[124]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 178 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 178 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2818
