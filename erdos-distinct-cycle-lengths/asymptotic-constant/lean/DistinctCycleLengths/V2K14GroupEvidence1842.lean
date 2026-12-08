module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1842
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 296), (298, 296), (240, 241), (298, 296), (284, 284), (298, 296), (277, 279), (277, 279), (298, 296), (240, 241), (240, 241), (296, 296), (277, 279), (298, 296), (284, 284), (284, 284), (277, 279), (277, 279), (277, 279), (296, 296), (296, 296)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1146,1150),[1, 13, 15]⟩,
  ⟨(1160,1164),[28, 43, 146]⟩,
  ⟨(1630,1632),[6, 14, 90]⟩,
  ⟨(1662,1674),[25]⟩,
  ⟨(1700,1708),[11, 17, 27]⟩,
  ⟨(1752,1760),[65, 109, 131]⟩,
  ⟨(1776,1788),[87]⟩,
  ⟨(2184,2190),[10, 18, 105]⟩,
  ⟨(2198,2200),[36, 46, 49, 55, 68, 77, 112, 115, 150]⟩,
  ⟨(2222,2224),[0, 2, 4, 5, 8, 16, 96, 102, 106]⟩,
  ⟨(2224,2226),[3, 93, 99]⟩,
  ⟨(2752,2758),[34, 53, 57, 61, 75, 83, 123, 127, 154]⟩,
  ⟨(2776,2782),[12, 20, 24, 26, 94, 104]⟩,
  ⟨(2780,2782),[22, 97, 101]⟩,
  ⟨(2790,2792),[29, 30, 37, 44, 45, 47, 48, 51, 52, 56, 58, 62, 66, 67, 74, 78, 80, 84, 113, 114, 117, 118, 124, 128, 148, 149, 152]⟩,
  ⟨(2792,2794),[31, 71, 121, 136, 140, 147]⟩,
  ⟨(2816,2818),[9, 19, 23, 88, 89, 91, 92, 95, 100]⟩,
  ⟨(3344,3350),[35, 42, 50, 54, 59, 60, 63, 64, 72, 76, 82, 86, 116, 125, 126, 129, 156, 160]⟩,
  ⟨(3348,3350),[40, 79, 119, 138, 142, 158]⟩,
  ⟨(3372,3374),[7, 21, 98, 103, 107, 108]⟩,
  ⟨(3384,3386),[33, 38, 41, 69, 70, 73, 110, 111, 122, 132, 133, 134, 135, 137, 141, 153, 155, 159]⟩,
  ⟨(3940,3942),[32, 39, 81, 85, 120, 130, 139, 143, 144, 145, 151, 157]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1842
