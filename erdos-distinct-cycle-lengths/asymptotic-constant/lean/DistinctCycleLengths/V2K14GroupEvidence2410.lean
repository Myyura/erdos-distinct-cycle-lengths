module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2410
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(287, 284), (287, 284), (284, 284), (287, 284), (284, 284), (287, 284), (246, 247), (246, 247), (246, 247), (288, 291), (288, 291), (288, 291), (296, 296), (287, 284), (287, 284), (284, 284), (288, 291), (288, 291), (288, 291), (296, 296), (296, 296)]
def word : Nat → Nat := fun i => (masks1_137[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1142),[28]⟩,
  ⟨(1136,1145),[50, 87]⟩,
  ⟨(1168,1174),[0, 13, 16]⟩,
  ⟨(1639,1644),[14, 35]⟩,
  ⟨(1642,1644),[127]⟩,
  ⟨(1704,1713),[65, 109]⟩,
  ⟨(1704,1716),[146]⟩,
  ⟨(1704,1722),[124]⟩,
  ⟨(1728,1746),[25]⟩,
  ⟨(1744,1756),[12, 17, 26]⟩,
  ⟨(2210,2212),[31, 55, 72, 99, 118]⟩,
  ⟨(2212,2213),[7, 40, 51, 90, 131, 154]⟩,
  ⟨(2212,2216),[3]⟩,
  ⟨(2215,2226),[10, 42]⟩,
  ⟨(2218,2226),[141]⟩,
  ⟨(2231,2236),[1, 2, 15, 34, 43, 47]⟩,
  ⟨(2234,2236),[128, 132, 133]⟩,
  ⟨(2780,2781),[68, 112]⟩,
  ⟨(2780,2784),[77, 94]⟩,
  ⟨(2780,2787),[136, 151]⟩,
  ⟨(2786,2794),[45, 58, 79, 97, 116]⟩,
  ⟨(2789,2794),[18, 38, 61, 104, 138, 152]⟩,
  ⟨(2792,2794),[21]⟩,
  ⟨(2802,2804),[32, 36, 37, 54, 59, 63, 71, 80, 84, 88, 89, 100, 110, 111, 119]⟩,
  ⟨(2804,2805),[6, 19, 23, 29, 30, 41, 52, 56, 57, 91, 95, 96, 130, 139, 143, 147, 148, 155]⟩,
  ⟨(2804,2808),[4, 8, 9]⟩,
  ⟨(2807,2818),[11, 27, 33, 48]⟩,
  ⟨(2810,2818),[140, 142]⟩,
  ⟨(3357,3362),[82, 121]⟩,
  ⟨(3360,3362),[75, 101]⟩,
  ⟨(3362,3363),[134, 156]⟩,
  ⟨(3372,3373),[69, 73, 74, 113, 114, 115]⟩,
  ⟨(3372,3376),[66, 67, 78, 93, 102, 106]⟩,
  ⟨(3372,3379),[125, 126, 137, 150, 157, 158]⟩,
  ⟨(3378,3386),[44, 46, 53, 64, 70, 85, 98, 108, 117, 123]⟩,
  ⟨(3381,3386),[5, 24, 39, 49, 60, 62, 103, 105, 129, 144, 153, 160]⟩,
  ⟨(3384,3386),[20, 22]⟩,
  ⟨(3949,3954),[81, 83, 120, 122]⟩,
  ⟨(3952,3954),[76, 86, 92, 107]⟩,
  ⟨(3954,3955),[135, 145, 149, 159]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2410
