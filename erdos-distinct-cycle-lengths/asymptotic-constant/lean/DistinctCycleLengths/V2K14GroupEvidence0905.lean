module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R905
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(286, 285), (299, 300), (291, 291), (307, 306), (291, 291), (291, 291), (291, 291), (291, 291), (291, 291), (286, 285), (286, 285), (291, 291), (291, 291), (286, 285), (286, 285)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1152,1154),[0, 2, 27, 42]⟩,
  ⟨(1176,1178),[28]⟩,
  ⟨(1463,1464),[7]⟩,
  ⟨(1470,1471),[3]⟩,
  ⟨(1734,1736),[1, 26, 41]⟩,
  ⟨(1758,1760),[14, 29]⟩,
  ⟨(2034,2035),[8, 9, 10, 17, 18, 19, 31, 32, 33, 47]⟩,
  ⟨(2040,2043),[4, 5, 6, 21, 22, 23, 35, 36, 37, 43]⟩,
  ⟨(2316,2318),[25, 40]⟩,
  ⟨(2340,2342),[12, 15, 30]⟩,
  ⟨(2604,2607),[20, 34, 48, 49, 50]⟩,
  ⟨(2610,2615),[24, 38, 44, 45, 46]⟩,
  ⟨(2898,2900),[39]⟩,
  ⟨(2922,2924),[11, 13, 16, 51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R905
