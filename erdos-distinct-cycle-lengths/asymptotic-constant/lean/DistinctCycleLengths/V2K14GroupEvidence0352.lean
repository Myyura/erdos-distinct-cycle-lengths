module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R352
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(348, 349), (139, 139), (348, 349), (276, 276), (345, 345), (357, 357), (276, 276), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279)]
def word : Nat → Nat := fun i => (masks0_102[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(974,977),[3]⟩,
  ⟨(980,981),[7]⟩,
  ⟨(1108,1110),[5]⟩,
  ⟨(1112,1116),[22]⟩,
  ⟨(1386,1388),[12]⟩,
  ⟨(1398,1400),[0]⟩,
  ⟨(1526,1529),[1]⟩,
  ⟨(1536,1539),[15]⟩,
  ⟨(1664,1667),[8, 14, 16]⟩,
  ⟨(1664,1668),[24]⟩,
  ⟨(1676,1679),[2, 4, 19]⟩,
  ⟨(1942,1946),[9, 10, 18]⟩,
  ⟨(1954,1958),[6, 21, 23]⟩,
  ⟨(2082,2087),[20]⟩,
  ⟨(2088,2091),[17]⟩,
  ⟨(2220,2225),[11]⟩,
  ⟨(2232,2237),[25]⟩,
  ⟨(2506,2510),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R352
