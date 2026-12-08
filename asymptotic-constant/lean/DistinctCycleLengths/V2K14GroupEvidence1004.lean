module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1004
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 274), (309, 308), (304, 303), (338, 327), (328, 332), (328, 332), (328, 332), (274, 274), (352, 356), (284, 274), (328, 332), (284, 274)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1183,1190),[0]⟩,
  ⟨(1183,1195),[15]⟩,
  ⟨(1212,1224),[6]⟩,
  ⟨(1236,1238),[26]⟩,
  ⟨(1549,1553),[2, 3]⟩,
  ⟨(1567,1573),[22]⟩,
  ⟨(1567,1578),[1]⟩,
  ⟨(1592,1596),[7]⟩,
  ⟨(1596,1597),[17]⟩,
  ⟨(1621,1630),[8, 13]⟩,
  ⟨(1818,1837),[16]⟩,
  ⟨(1846,1847),[5]⟩,
  ⟨(1871,1885),[11]⟩,
  ⟨(1894,1900),[25]⟩,
  ⟨(2116,2130),[18, 19]⟩,
  ⟨(2121,2135),[28]⟩,
  ⟨(2126,2135),[4]⟩,
  ⟨(2140,2164),[14]⟩,
  ⟨(2145,2164),[20]⟩,
  ⟨(2149,2150),[23, 27]⟩,
  ⟨(2482,2493),[21]⟩,
  ⟨(2506,2527),[12]⟩,
  ⟨(2516,2535),[24]⟩,
  ⟨(2535,2541),[10]⟩,
  ⟨(2615,2622),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1004
