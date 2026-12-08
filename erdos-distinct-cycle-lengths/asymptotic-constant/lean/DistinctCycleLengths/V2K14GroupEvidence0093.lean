module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R93
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(306, 296), (308, 312), (308, 312), (308, 312), (308, 312), (308, 312), (308, 312), (306, 296), (308, 312), (306, 296), (317, 324), (315, 308)]
def word : Nat → Nat := fun i => (masks0_62[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1216,1228),[15, 26]⟩,
  ⟨(1228,1237),[0]⟩,
  ⟨(1240,1246),[6]⟩,
  ⟨(1538,1544),[3, 7, 22]⟩,
  ⟨(1547,1556),[1, 8, 13, 17]⟩,
  ⟨(1556,1568),[2]⟩,
  ⟨(1840,1844),[11]⟩,
  ⟨(1852,1853),[5, 16]⟩,
  ⟨(1862,1864),[25]⟩,
  ⟨(2136,2150),[19]⟩,
  ⟨(2148,2159),[4, 20, 23, 27]⟩,
  ⟨(2160,2168),[14, 18, 28]⟩,
  ⟨(2469,2476),[12, 21, 24]⟩,
  ⟨(2473,2508),[9]⟩,
  ⟨(2478,2488),[10]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R93
