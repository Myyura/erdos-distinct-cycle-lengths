module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3059
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 244), (291, 292), (316, 380), (303, 304), (267, 268), (2, 66), (279, 268), (339, 341), (159, 146), (243, 268), (281, 292), (339, 341), (319, 383)]
def word : Nat → Nat := fun i => (masks0_111[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(926,1055),[0]⟩,
  ⟨(959,974),[3]⟩,
  ⟨(1106,1108),[4]⟩,
  ⟨(1130,1132),[2]⟩,
  ⟨(1341,1472),[21]⟩,
  ⟨(1352,1445),[10]⟩,
  ⟨(1450,1579),[5]⟩,
  ⟨(1522,1527),[1]⟩,
  ⟨(1622,1764),[23]⟩,
  ⟨(1629,1761),[20]⟩,
  ⟨(1630,1632),[8]⟩,
  ⟨(1632,1776),[19]⟩,
  ⟨(1633,1737),[16]⟩,
  ⟨(1646,1740),[11]⟩,
  ⟨(1667,1749),[12]⟩,
  ⟨(1910,2053),[22]⟩,
  ⟨(1913,2068),[25]⟩,
  ⟨(1920,2065),[18]⟩,
  ⟨(1927,2032),[17]⟩,
  ⟨(1948,2041),[14]⟩,
  ⟨(1961,2044),[13]⟩,
  ⟨(1974,2103),[9]⟩,
  ⟨(2022,2027),[6]⟩,
  ⟨(2201,2357),[24]⟩,
  ⟨(2242,2336),[15]⟩,
  ⟨(2371,2493),[7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3059
