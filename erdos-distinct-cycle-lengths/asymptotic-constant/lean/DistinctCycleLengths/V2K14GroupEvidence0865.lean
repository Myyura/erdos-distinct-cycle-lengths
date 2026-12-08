module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R865
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 243), (242, 243), (242, 243), (326, 317), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1426,1431),[0, 1, 3, 7]⟩,
  ⟨(1433,1438),[15, 29]⟩,
  ⟨(1570,1575),[6, 13, 44, 50]⟩,
  ⟨(1577,1582),[18, 40]⟩,
  ⟨(1740,1746),[2, 5, 11, 43]⟩,
  ⟨(1748,1752),[16, 36]⟩,
  ⟨(1884,1890),[8, 56]⟩,
  ⟨(1892,1896),[19, 31]⟩,
  ⟨(2368,2376),[4, 9, 14, 46, 51, 53]⟩,
  ⟨(2378,2380),[17, 22, 23, 30, 33, 41]⟩,
  ⟨(2512,2520),[48]⟩,
  ⟨(2522,2524),[27, 39]⟩,
  ⟨(2682,2691),[10, 12, 45, 47, 49, 52, 54, 55]⟩,
  ⟨(2693,2694),[20, 21, 24, 26, 28, 32, 35, 37, 38, 42]⟩,
  ⟨(2837,2838),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R865
