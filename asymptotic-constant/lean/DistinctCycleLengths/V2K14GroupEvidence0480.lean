module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R480
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 309), (312, 309), (312, 309), (312, 309), (200, 202), (204, 204), (196, 198), (312, 314), (312, 314), (312, 309), (312, 309), (308, 312), (308, 312), (308, 312), (308, 312)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1232,1248),[14]⟩,
  ⟨(1236,1248),[15, 28, 41]⟩,
  ⟨(1240,1252),[4, 9]⟩,
  ⟨(1640,1644),[0, 2, 3, 11, 16, 19, 44, 51]⟩,
  ⟨(1648,1650),[1, 7, 30, 35]⟩,
  ⟨(2256,2268),[10, 13, 24, 27]⟩,
  ⟨(2262,2264),[18, 25, 29, 31, 32, 38, 42, 45]⟩,
  ⟨(2264,2272),[5, 8, 46, 49]⟩,
  ⟨(2264,2274),[6, 12, 34, 39]⟩,
  ⟨(2268,2272),[17, 22, 43, 48]⟩,
  ⟨(2880,2886),[37, 40, 50, 53]⟩,
  ⟨(2888,2890),[20, 23, 33, 36]⟩,
  ⟨(2888,2892),[21, 26, 47, 52]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R480
