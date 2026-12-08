module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1416
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 284), (287, 289), (283, 284), (287, 289), (283, 284), (283, 284), (283, 284), (283, 284), (287, 289), (287, 289), (283, 284), (283, 284)]
def word : Nat → Nat := fun i => (masks0_101[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1141),[0, 1, 19, 23]⟩,
  ⟨(1140,1146),[3, 7]⟩,
  ⟨(1702,1709),[5, 8, 15, 16]⟩,
  ⟨(1706,1714),[2, 6, 10, 13, 14, 18, 21, 24]⟩,
  ⟨(1710,1719),[4, 9, 25, 26]⟩,
  ⟨(2264,2272),[17]⟩,
  ⟨(2276,2287),[11, 12, 20, 22]⟩,
  ⟨(2280,2292),[27]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1416
