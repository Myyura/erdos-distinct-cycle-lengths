module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1851
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(323, 321), (323, 321), (236, 237), (323, 321), (276, 276), (323, 321), (277, 279), (277, 279), (323, 321), (236, 237), (215, 216), (276, 276), (277, 279), (323, 321), (276, 276), (276, 276), (277, 279), (277, 279), (277, 279), (276, 276), (276, 276)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1106,1110),[1, 13, 15]⟩,
  ⟨(1194,1198),[28, 43, 146]⟩,
  ⟨(1651,1653),[6, 90]⟩,
  ⟨(1660,1668),[11, 17, 27]⟩,
  ⟨(1662,1674),[25]⟩,
  ⟨(1672,1674),[14]⟩,
  ⟨(1836,1844),[65, 109, 131]⟩,
  ⟨(1926,1938),[87]⟩,
  ⟨(2203,2205),[4, 5, 8, 46, 49, 68, 96, 102, 106, 112, 115, 150]⟩,
  ⟨(2205,2211),[18, 105]⟩,
  ⟨(2224,2226),[0, 2, 16, 36, 55, 77]⟩,
  ⟨(2226,2232),[10]⟩,
  ⟨(2295,2297),[3, 93]⟩,
  ⟨(2316,2318),[99]⟩,
  ⟨(2755,2757),[47, 48, 51, 52, 58, 62, 74, 80, 84, 113, 114, 117, 118, 124, 128, 148, 149, 152]⟩,
  ⟨(2757,2763),[20, 24, 57, 61, 83, 94, 104, 123, 127, 154]⟩,
  ⟨(2776,2778),[29, 30, 37, 44, 45, 56, 66, 67, 78]⟩,
  ⟨(2778,2784),[12, 26, 34, 53, 75]⟩,
  ⟨(2847,2849),[9, 19, 23, 31, 71, 91, 92, 95, 136, 147]⟩,
  ⟨(2851,2853),[22, 101]⟩,
  ⟨(2868,2870),[88, 89, 100, 121, 140]⟩,
  ⟨(2872,2874),[97]⟩,
  ⟨(3309,3315),[50, 59, 60, 63, 72, 82, 116, 125, 126, 129, 156, 160]⟩,
  ⟨(3330,3336),[35, 42, 54, 64, 76, 86]⟩,
  ⟨(3399,3401),[33, 38, 41, 69, 70, 73, 134, 135, 137, 153, 155, 159]⟩,
  ⟨(3403,3405),[7, 21, 40, 79, 103, 107, 142, 158]⟩,
  ⟨(3420,3422),[110, 111, 122, 132, 133, 141]⟩,
  ⟨(3424,3426),[98, 108, 119, 138]⟩,
  ⟨(3955,3957),[32, 39, 81, 85, 143, 144, 151, 157]⟩,
  ⟨(3976,3978),[120, 130, 139, 145]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1851
