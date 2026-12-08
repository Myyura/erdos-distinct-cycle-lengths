module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1174
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 261), (352, 314), (290, 274), (302, 298), (167, 154), (268, 281), (278, 274), (340, 324), (316, 343), (318, 360), (281, 271), (288, 288)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(899,934),[14]⟩,
  ⟨(915,974),[13]⟩,
  ⟨(1114,1115),[2]⟩,
  ⟨(1121,1122),[0]⟩,
  ⟨(1366,1393),[7]⟩,
  ⟨(1405,1410),[17]⟩,
  ⟨(1468,1546),[12]⟩,
  ⟨(1498,1572),[15]⟩,
  ⟨(1623,1637),[21]⟩,
  ⟨(1654,1676),[5]⟩,
  ⟨(1659,1661),[1, 3]⟩,
  ⟨(1664,1684),[23]⟩,
  ⟨(1664,1693),[4]⟩,
  ⟨(1681,1688),[22]⟩,
  ⟨(1906,1925),[19]⟩,
  ⟨(1915,1938),[9]⟩,
  ⟨(1918,1972),[10]⟩,
  ⟨(1923,1935),[18]⟩,
  ⟨(1935,1939),[8]⟩,
  ⟨(1964,1976),[20]⟩,
  ⟨(2014,2091),[11]⟩,
  ⟨(2036,2111),[16]⟩,
  ⟨(2189,2202),[24]⟩,
  ⟨(2218,2227),[6]⟩,
  ⟨(2464,2468),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1174
