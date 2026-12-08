module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1107
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 271), (333, 330), (276, 274), (276, 274), (162, 159), (252, 274), (276, 274), (345, 342), (333, 330), (333, 354), (276, 271), (300, 283)]
def word : Nat → Nat := fun i => (masks0_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(942,955),[13]⟩,
  ⟨(943,954),[14]⟩,
  ⟨(1102,1104),[2]⟩,
  ⟨(1102,1128),[0]⟩,
  ⟨(1356,1391),[3]⟩,
  ⟨(1379,1392),[21]⟩,
  ⟨(1494,1515),[12]⟩,
  ⟨(1503,1530),[15]⟩,
  ⟨(1632,1638),[1, 9]⟩,
  ⟨(1638,1656),[7]⟩,
  ⟨(1644,1674),[17]⟩,
  ⟨(1650,1680),[8]⟩,
  ⟨(1668,1674),[19]⟩,
  ⟨(1668,1686),[18]⟩,
  ⟨(1920,1921),[23]⟩,
  ⟨(1932,1933),[5]⟩,
  ⟨(1932,1945),[4]⟩,
  ⟨(1933,1944),[24]⟩,
  ⟨(1933,1968),[22]⟩,
  ⟨(1945,1956),[6]⟩,
  ⟨(2022,2051),[11]⟩,
  ⟨(2034,2039),[16]⟩,
  ⟨(2192,2208),[10]⟩,
  ⟨(2228,2244),[20]⟩,
  ⟨(2424,2452),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1107
