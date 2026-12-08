module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1256
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 271), (355, 305), (278, 262), (278, 274), (167, 159), (286, 271), (288, 288), (350, 316), (324, 379), (318, 360), (256, 269), (302, 298)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(892,957),[14]⟩,
  ⟨(898,1008),[13]⟩,
  ⟨(1105,1110),[0]⟩,
  ⟨(1126,1132),[2]⟩,
  ⟨(1376,1410),[7]⟩,
  ⟨(1397,1401),[17]⟩,
  ⟨(1455,1563),[15]⟩,
  ⟨(1518,1596),[12]⟩,
  ⟨(1626,1660),[5]⟩,
  ⟨(1635,1638),[1]⟩,
  ⟨(1657,1658),[3, 21]⟩,
  ⟨(1663,1685),[23]⟩,
  ⟨(1672,1708),[4]⟩,
  ⟨(1697,1707),[22]⟩,
  ⟨(1907,1908),[19]⟩,
  ⟨(1920,1945),[9]⟩,
  ⟨(1947,1957),[20]⟩,
  ⟨(1954,1955),[18]⟩,
  ⟨(1957,1964),[8]⟩,
  ⟨(1960,1970),[10]⟩,
  ⟨(1985,2091),[16]⟩,
  ⟨(2024,2105),[11]⟩,
  ⟨(2207,2214),[6]⟩,
  ⟨(2217,2242),[24]⟩,
  ⟨(2455,2477),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1256
