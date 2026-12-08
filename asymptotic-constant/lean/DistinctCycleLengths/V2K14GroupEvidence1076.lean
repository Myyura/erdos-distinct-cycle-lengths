module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1076
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 295), (323, 325), (323, 325), (323, 324), (323, 326), (323, 325), (323, 325), (300, 300), (323, 325), (300, 295), (323, 325), (300, 295)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1240,1246),[6]⟩,
  ⟨(1241,1246),[0]⟩,
  ⟨(1244,1246),[15]⟩,
  ⟨(1245,1246),[26]⟩,
  ⟨(1592,1594),[7]⟩,
  ⟨(1592,1595),[2, 3, 8, 13]⟩,
  ⟨(1592,1596),[1]⟩,
  ⟨(1592,1600),[17, 22]⟩,
  ⟨(1889,1892),[11]⟩,
  ⟨(1891,1892),[5]⟩,
  ⟨(1892,1895),[16, 25]⟩,
  ⟨(2184,2192),[14]⟩,
  ⟨(2186,2192),[4]⟩,
  ⟨(2189,2192),[18, 19]⟩,
  ⟨(2190,2192),[20, 28]⟩,
  ⟨(2191,2192),[23, 27]⟩,
  ⟨(2538,2539),[10]⟩,
  ⟨(2538,2540),[12]⟩,
  ⟨(2538,2545),[21]⟩,
  ⟨(2538,2546),[24]⟩,
  ⟨(2584,2600),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1076
