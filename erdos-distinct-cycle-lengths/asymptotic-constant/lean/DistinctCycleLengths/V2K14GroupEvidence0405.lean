module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R405
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (304, 307), (223, 221), (311, 308), (287, 286), (375, 374), (304, 306), (319, 318), (297, 301), (280, 282), (321, 325), (311, 310)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1182,1184),[3]⟩,
  ⟨(1200,1207),[26]⟩,
  ⟨(1205,1206),[8]⟩,
  ⟨(1216,1222),[1]⟩,
  ⟨(1427,1429),[0]⟩,
  ⟨(1433,1437),[18]⟩,
  ⟨(1439,1440),[7]⟩,
  ⟨(1463,1469),[2]⟩,
  ⟨(1591,1597),[6]⟩,
  ⟨(1611,1613),[14, 16]⟩,
  ⟨(1623,1628),[25]⟩,
  ⟨(1790,1792),[5]⟩,
  ⟨(1810,1812),[19]⟩,
  ⟨(1822,1827),[22]⟩,
  ⟨(1848,1855),[10]⟩,
  ⟨(2021,2022),[27]⟩,
  ⟨(2045,2047),[20]⟩,
  ⟨(2047,2054),[9]⟩,
  ⟨(2055,2064),[28]⟩,
  ⟨(2165,2169),[4]⟩,
  ⟨(2175,2182),[11, 12]⟩,
  ⟨(2197,2200),[23]⟩,
  ⟨(2422,2425),[13]⟩,
  ⟨(2430,2434),[15]⟩,
  ⟨(2430,2435),[24]⟩,
  ⟨(2454,2460),[21]⟩,
  ⟨(2466,2468),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R405
