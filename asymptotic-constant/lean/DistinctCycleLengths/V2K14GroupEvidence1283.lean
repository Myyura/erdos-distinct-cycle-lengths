module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1283
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(160, 157), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (160, 157), (160, 157), (136, 138), (136, 138), (160, 157), (160, 157)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1184),[0, 2, 28, 29, 43]⟩,
  ⟨(1680,1694),[3, 4, 5, 7, 8, 9, 18, 22, 32, 36]⟩,
  ⟨(1728,1732),[1, 15, 27, 30, 42]⟩,
  ⟨(2272,2284),[13, 16, 26, 31, 41]⟩,
  ⟨(2320,2322),[6, 10, 19, 20, 21, 23, 24, 25, 33, 34, 35, 37, 38, 39, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2720,2760),[11]⟩,
  ⟨(2816,2836),[12, 14, 17, 40, 52]⟩,
  ⟨(2950,2960),[47, 51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1283
