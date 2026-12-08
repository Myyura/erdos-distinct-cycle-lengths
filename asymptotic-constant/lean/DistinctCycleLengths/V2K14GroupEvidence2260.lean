module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2260
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(323, 298), (299, 298), (299, 298), (323, 298), (189, 186), (189, 186), (189, 186), (288, 312), (288, 312), (312, 312), (312, 312), (312, 312), (312, 312), (299, 298), (299, 298), (315, 318), (315, 318), (315, 318), (315, 318), (315, 318), (315, 318)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1196),[143]⟩,
  ⟨(1192,1244),[57, 100]⟩,
  ⟨(1521,1578),[18, 40]⟩,
  ⟨(1569,1578),[6, 13, 44, 50]⟩,
  ⟨(1830,1884),[19, 31]⟩,
  ⟨(1878,1884),[8]⟩,
  ⟨(1890,1908),[56]⟩,
  ⟨(1910,1915),[0, 1, 3, 7, 15, 29, 61, 70, 102, 123, 144, 150]⟩,
  ⟨(2228,2230),[2, 5, 11, 16, 36, 43, 60, 85, 110, 114, 149, 176]⟩,
  ⟨(2460,2520),[27, 39]⟩,
  ⟨(2506,2513),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2506,2561),[58, 64, 101, 107]⟩,
  ⟨(2508,2520),[48]⟩,
  ⟨(2769,2826),[25, 34]⟩,
  ⟨(2806,2852),[17, 33, 158, 169]⟩,
  ⟨(2824,2828),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2824,2876),[63, 90, 106, 133]⟩,
  ⟨(2852,2854),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2860,2864),[14, 22, 41, 46, 51, 53, 75, 97, 131, 135, 155, 181]⟩,
  ⟨(3121,3170),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3169,3170),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3175,3182),[28, 42, 49, 52, 54, 55, 89, 96, 122, 141, 180, 185]⟩,
  ⟨(3448,3452),[62, 72, 76, 83, 108, 115, 124, 126, 148, 151, 162, 167]⟩,
  ⟨(3458,3460),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3460,3506),[69, 95, 112, 138]⟩,
  ⟨(3766,3767),[66, 73, 74, 78, 82, 86, 87, 93, 111, 116, 120, 121, 125, 127, 130, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3773,3778),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3778,3821),[94, 99, 137, 142]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 186 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 186 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2260
