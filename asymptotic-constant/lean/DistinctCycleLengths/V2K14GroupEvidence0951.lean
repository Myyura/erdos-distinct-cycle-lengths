module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R951
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 282), (305, 306), (281, 282), (281, 282), (305, 306), (281, 282), (305, 306), (305, 306), (305, 306), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282)]
def word : Nat → Nat := fun i => (masks0_155[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1148,1152),[1, 48]⟩,
  ⟨(1172,1176),[0, 2, 29]⟩,
  ⟨(1429,1434),[6, 19]⟩,
  ⟨(1710,1716),[4, 49]⟩,
  ⟨(1734,1740),[3]⟩,
  ⟨(1758,1764),[24, 28]⟩,
  ⟨(1991,1998),[34, 47]⟩,
  ⟨(2015,2022),[8, 12, 13, 16, 17, 21, 32, 36, 37, 40, 41, 45]⟩,
  ⟨(2039,2046),[7, 10, 11, 14, 15, 18]⟩,
  ⟨(2272,2280),[5, 50]⟩,
  ⟨(2320,2328),[25, 30]⟩,
  ⟨(2344,2352),[22]⟩,
  ⟨(2601,2610),[35, 38, 39, 42, 43, 46]⟩,
  ⟨(2625,2634),[9, 20, 33, 44]⟩,
  ⟨(2810,2820),[51]⟩,
  ⟨(2882,2892),[27, 31]⟩,
  ⟨(2906,2916),[23, 26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R951
