module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R361
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 294), (282, 283), (282, 283), (282, 283), (305, 303), (282, 283), (282, 283), (282, 283), (282, 283), (293, 294), (293, 294), (282, 283), (282, 283), (293, 294), (293, 294)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1150,1154),[2, 27, 28, 42]⟩,
  ⟨(1173,1174),[0]⟩,
  ⟨(1410,1415),[7]⟩,
  ⟨(1433,1435),[3]⟩,
  ⟨(1714,1720),[14, 26, 41]⟩,
  ⟨(1737,1740),[1, 29]⟩,
  ⟨(1996,2003),[4, 5, 10, 18, 19, 21, 32, 33, 35, 47]⟩,
  ⟨(2019,2023),[6, 8, 9, 17, 22, 23, 31, 36, 37, 43]⟩,
  ⟨(2278,2286),[12, 40]⟩,
  ⟨(2301,2306),[15, 25, 30]⟩,
  ⟨(2582,2591),[24, 38, 44, 45, 50]⟩,
  ⟨(2605,2611),[20, 34, 46, 48, 49]⟩,
  ⟨(2842,2852),[11]⟩,
  ⟨(2865,2872),[13, 16, 39, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R361
