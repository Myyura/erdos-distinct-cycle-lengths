module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1132
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(130, 144), (339, 345), (339, 345), (339, 345), (339, 345), (268, 272), (268, 272), (268, 272), (268, 272), (308, 264), (284, 288), (268, 272), (268, 272), (284, 288), (308, 264)]
def word : Nat → Nat := fun i => (masks0_138[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(954,986),[0, 26]⟩,
  ⟨(1096,1128),[2, 38]⟩,
  ⟨(1104,1120),[25]⟩,
  ⟨(1498,1522),[1, 14]⟩,
  ⟨(1612,1650),[3, 7]⟩,
  ⟨(1640,1664),[24, 37]⟩,
  ⟨(1896,1938),[5, 9, 15, 19]⟩,
  ⟨(1914,1920),[4, 8, 27, 31]⟩,
  ⟨(2034,2066),[13, 23]⟩,
  ⟨(2160,2224),[36]⟩,
  ⟨(2178,2228),[28, 32]⟩,
  ⟨(2180,2226),[17, 21]⟩,
  ⟨(2202,2204),[6, 10, 16, 20, 29, 33, 39, 43]⟩,
  ⟨(2466,2512),[30, 34, 40, 44]⟩,
  ⟨(2488,2490),[18, 22, 41, 45]⟩,
  ⟨(2586,2594),[12, 35]⟩,
  ⟨(2754,2796),[42, 46]⟩,
  ⟨(2964,3012),[11]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1132
