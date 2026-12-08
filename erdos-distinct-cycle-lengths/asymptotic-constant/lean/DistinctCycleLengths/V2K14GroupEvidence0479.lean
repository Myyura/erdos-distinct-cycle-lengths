module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R479
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(309, 306), (309, 306), (309, 306), (309, 306), (201, 203), (204, 204), (197, 199), (313, 315), (313, 315), (309, 306), (309, 306), (311, 315), (311, 315), (311, 315), (311, 315)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1224,1236),[15, 28, 41]⟩,
  ⟨(1244,1260),[14]⟩,
  ⟨(1248,1260),[4, 9]⟩,
  ⟨(1640,1644),[0, 3, 16, 19]⟩,
  ⟨(1641,1645),[2, 11, 44, 51]⟩,
  ⟨(1647,1649),[1, 7, 30, 35]⟩,
  ⟨(2256,2258),[29, 32, 42, 45]⟩,
  ⟨(2257,2259),[18, 25, 31, 38]⟩,
  ⟨(2261,2265),[17, 22, 43, 48]⟩,
  ⟨(2262,2274),[10, 13, 24, 27]⟩,
  ⟨(2267,2275),[5, 8, 46, 49]⟩,
  ⟨(2269,2279),[6, 12, 34, 39]⟩,
  ⟨(2880,2886),[37, 40, 50, 53]⟩,
  ⟨(2885,2887),[20, 23, 33, 36]⟩,
  ⟨(2887,2891),[21, 26, 47, 52]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 54 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 54 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R479
