module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R728
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 294), (271, 270), (348, 348), (319, 318), (304, 304), (295, 294), (336, 336), (311, 310), (271, 270), (316, 316), (312, 312), (329, 329)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1182),[1]⟩,
  ⟨(1221,1223),[8]⟩,
  ⟨(1228,1230),[3]⟩,
  ⟨(1232,1234),[26]⟩,
  ⟨(1486,1491),[14]⟩,
  ⟨(1515,1518),[25]⟩,
  ⟨(1538,1541),[16]⟩,
  ⟨(1566,1569),[7]⟩,
  ⟨(1586,1589),[18]⟩,
  ⟨(1587,1588),[6]⟩,
  ⟨(1595,1596),[2]⟩,
  ⟨(1611,1612),[0]⟩,
  ⟨(1793,1797),[10]⟩,
  ⟨(1828,1832),[22]⟩,
  ⟨(1868,1870),[5]⟩,
  ⟨(1913,1915),[19]⟩,
  ⟨(2071,2076),[23]⟩,
  ⟨(2098,2103),[11]⟩,
  ⟨(2143,2146),[4]⟩,
  ⟨(2150,2153),[12]⟩,
  ⟨(2155,2158),[28]⟩,
  ⟨(2158,2161),[9]⟩,
  ⟨(2171,2174),[27]⟩,
  ⟨(2178,2181),[20]⟩,
  ⟨(2468,2472),[24]⟩,
  ⟨(2481,2485),[13]⟩,
  ⟨(2485,2489),[21]⟩,
  ⟨(2509,2513),[15]⟩,
  ⟨(2541,2545),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R728
