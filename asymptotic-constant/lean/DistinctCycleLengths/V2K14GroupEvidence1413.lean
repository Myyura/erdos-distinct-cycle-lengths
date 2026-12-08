module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1413
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(291, 292), (347, 348), (268, 264), (292, 288), (281, 284), (340, 340), (272, 272), (292, 288), (338, 336), (286, 288), (321, 320), (302, 304)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1188),[26]⟩,
  ⟨(1212,1213),[8]⟩,
  ⟨(1240,1241),[3]⟩,
  ⟨(1240,1244),[1]⟩,
  ⟨(1414,1416),[0]⟩,
  ⟨(1420,1429),[18]⟩,
  ⟨(1452,1461),[7]⟩,
  ⟨(1508,1510),[2]⟩,
  ⟨(1520,1526),[16]⟩,
  ⟨(1521,1524),[6]⟩,
  ⟨(1556,1562),[14]⟩,
  ⟨(1588,1593),[25]⟩,
  ⟨(1724,1725),[19]⟩,
  ⟨(1787,1788),[5]⟩,
  ⟨(1848,1857),[22]⟩,
  ⟨(1888,1891),[10]⟩,
  ⟨(2056,2058),[27]⟩,
  ⟨(2080,2087),[20]⟩,
  ⟨(2112,2119),[9]⟩,
  ⟨(2119,2128),[4]⟩,
  ⟨(2128,2130),[12]⟩,
  ⟨(2148,2154),[28]⟩,
  ⟨(2164,2166),[11]⟩,
  ⟨(2191,2192),[23]⟩,
  ⟨(2368,2378),[17]⟩,
  ⟨(2388,2394),[15]⟩,
  ⟨(2396,2403),[24]⟩,
  ⟨(2400,2403),[21]⟩,
  ⟨(2432,2438),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1413
