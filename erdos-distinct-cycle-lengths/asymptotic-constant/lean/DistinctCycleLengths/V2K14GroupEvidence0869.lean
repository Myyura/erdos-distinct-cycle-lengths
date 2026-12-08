module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R869
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 245), (305, 305), (305, 305), (255, 256), (255, 256), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1439,1442),[1, 3, 15, 29]⟩,
  ⟨(1461,1466),[18, 40]⟩,
  ⟨(1561,1564),[0, 7]⟩,
  ⟨(1585,1590),[6, 13, 44, 50]⟩,
  ⟨(1756,1760),[2, 11, 16, 36]⟩,
  ⟨(1778,1784),[19, 31]⟩,
  ⟨(1878,1882),[5, 43]⟩,
  ⟨(1902,1908),[8, 56]⟩,
  ⟨(2388,2394),[17, 33]⟩,
  ⟨(2390,2396),[4, 9, 22, 23, 30, 41, 46, 53]⟩,
  ⟨(2412,2420),[27, 39]⟩,
  ⟨(2512,2518),[14, 51]⟩,
  ⟨(2536,2544),[48]⟩,
  ⟨(2705,2712),[20, 26, 32, 38]⟩,
  ⟨(2707,2714),[10, 12, 21, 24, 28, 35, 37, 42, 45, 47, 52, 54]⟩,
  ⟨(2729,2738),[25, 34]⟩,
  ⟨(2829,2836),[49, 55]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R869
