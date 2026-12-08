module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1266
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 277), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (277, 277), (277, 277), (278, 279), (278, 279), (277, 277), (277, 277)]
def word : Nat → Nat := fun i => (masks0_130[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1112),[0, 28, 29]⟩,
  ⟨(1111,1114),[8, 33]⟩,
  ⟨(1665,1668),[21, 50]⟩,
  ⟨(1666,1670),[1, 2, 14, 15, 30, 31, 41]⟩,
  ⟨(1667,1672),[3, 5, 7, 9, 18, 22]⟩,
  ⟨(2220,2224),[32, 42, 44]⟩,
  ⟨(2221,2226),[6, 10, 19, 20, 23, 24, 34, 35, 37, 38, 45, 46, 48, 49]⟩,
  ⟨(2222,2228),[12, 13, 26, 27, 39, 51]⟩,
  ⟨(2223,2230),[4, 36]⟩,
  ⟨(2776,2782),[17, 40, 43, 52]⟩,
  ⟨(2777,2784),[25, 47]⟩,
  ⟨(2778,2786),[16]⟩,
  ⟨(2780,2790),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1266
