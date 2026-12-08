module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1819
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 319), (317, 319), (317, 319), (317, 319), (194, 192), (194, 192), (190, 188), (310, 308), (310, 308), (310, 308), (310, 308), (310, 308), (310, 308), (317, 319), (317, 319), (282, 285), (282, 285), (282, 285), (282, 285), (282, 285), (282, 285)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1268,1276),[57, 100, 143]⟩,
  ⟨(1466,1471),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1692,1710),[56]⟩,
  ⟨(1802,1804),[8, 19, 31]⟩,
  ⟨(1919,1920),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1923,1924),[1, 29, 102, 123]⟩,
  ⟨(2202,2204),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2206,2208),[11, 16, 110, 114]⟩,
  ⟨(2368,2372),[27, 39, 48]⟩,
  ⟨(2554,2557),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2558,2561),[59, 80, 145, 166]⟩,
  ⟨(2703,2706),[25, 34]⟩,
  ⟨(2766,2774),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2770,2778),[41, 46, 131, 135]⟩,
  ⟨(2820,2822),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2824,2826),[4, 23, 105, 119]⟩,
  ⟨(2836,2842),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2840,2846),[67, 71, 153, 157]⟩,
  ⟨(3048,3059),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3052,3063),[28, 54, 122, 141]⟩,
  ⟨(3104,3105),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3108,3109),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3400,3412),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3404,3416),[88, 92, 174, 178]⟩,
  ⟨(3456,3458),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3460,3462),[62, 76, 148, 162]⟩,
  ⟨(3682,3697),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3686,3701),[79, 98, 165, 184]⟩,
  ⟨(3738,3743),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3742,3747),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1819
