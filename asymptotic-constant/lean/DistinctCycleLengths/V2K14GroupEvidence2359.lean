module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2359
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 270), (310, 306), (267, 270), (310, 306), (267, 270), (267, 270), (267, 270), (310, 306), (267, 270), (267, 270), (267, 270), (310, 306), (267, 270), (267, 270), (267, 270), (310, 306), (310, 306), (267, 270), (310, 306), (267, 270), (267, 270)]
def word : Nat → Nat := fun i => (masks1_125[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1152,1154),[0, 5, 23, 38, 94]⟩,
  ⟨(1421,1422),[26, 47, 115, 132]⟩,
  ⟨(1688,1692),[6, 21, 35]⟩,
  ⟨(1912,1926),[7, 50]⟩,
  ⟨(1955,1962),[14, 48, 106, 133]⟩,
  ⟨(2179,2196),[1, 2, 3, 19, 31, 139, 140, 146, 150, 162]⟩,
  ⟨(2222,2232),[22, 33, 159]⟩,
  ⟨(2304,2308),[73]⟩,
  ⟨(2446,2466),[99, 135]⟩,
  ⟨(2489,2502),[11, 53, 103, 138]⟩,
  ⟨(2532,2538),[8, 12, 13, 15, 16, 17, 27, 28, 29, 43, 49, 51, 52, 68, 69, 72, 80, 81, 84, 86]⟩,
  ⟨(2756,2772),[34, 147, 160]⟩,
  ⟨(2799,2808),[4, 20, 24, 25, 32, 36, 37, 39, 40, 41, 54, 55, 60, 64, 76, 95, 96, 97, 111, 120, 145, 149, 151, 152, 161, 163, 164, 175, 176, 179]⟩,
  ⟨(2842,2844),[61, 74]⟩,
  ⟨(3023,3042),[9, 70, 101, 156]⟩,
  ⟨(3066,3078),[100, 104, 105, 107, 108, 109, 116, 117, 118, 128, 134, 136, 137, 154, 155, 158, 166, 167, 170, 172]⟩,
  ⟨(3150,3152),[18, 30, 44, 45, 46, 71, 83, 85, 87, 88]⟩,
  ⟨(3290,3312),[143, 148, 165]⟩,
  ⟨(3376,3384),[57, 62, 79]⟩,
  ⟨(3419,3420),[42, 59, 63, 65, 66, 75, 77, 78, 89, 90, 93, 98, 112, 113, 114, 121, 122, 123, 124, 125, 126, 178]⟩,
  ⟨(3557,3582),[10, 82, 102, 168]⟩,
  ⟨(3686,3690),[110, 119, 129, 130, 131, 157, 169, 171, 173, 174]⟩,
  ⟨(3738,3780),[142]⟩,
  ⟨(3824,3852),[141, 144, 153, 177]⟩,
  ⟨(3910,3924),[56, 58, 67, 91]⟩,
  ⟨(4032,4039),[92, 127]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2359
