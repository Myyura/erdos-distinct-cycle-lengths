module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1575
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 304), (292, 298), (319, 321), (288, 282), (306, 313), (292, 299), (327, 331), (297, 307), (268, 265), (309, 303), (316, 320), (363, 363)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1201,1206),[26]⟩,
  ⟨(1212,1221),[3]⟩,
  ⟨(1217,1235),[1]⟩,
  ⟨(1223,1225),[8]⟩,
  ⟨(1472,1490),[14]⟩,
  ⟨(1499,1521),[16]⟩,
  ⟨(1503,1505),[7]⟩,
  ⟨(1516,1517),[18]⟩,
  ⟨(1536,1554),[25]⟩,
  ⟨(1607,1616),[6]⟩,
  ⟨(1617,1633),[2]⟩,
  ⟨(1618,1632),[0]⟩,
  ⟨(1795,1821),[22]⟩,
  ⟨(1830,1832),[10]⟩,
  ⟨(1845,1860),[5]⟩,
  ⟨(1890,1899),[19]⟩,
  ⟨(2079,2082),[11]⟩,
  ⟨(2106,2113),[12]⟩,
  ⟨(2116,2130),[9]⟩,
  ⟨(2121,2149),[23]⟩,
  ⟨(2127,2144),[20]⟩,
  ⟨(2164,2177),[28]⟩,
  ⟨(2165,2176),[27]⟩,
  ⟨(2192,2211),[4]⟩,
  ⟨(2428,2460),[24]⟩,
  ⟨(2457,2458),[13]⟩,
  ⟨(2484,2514),[15]⟩,
  ⟨(2495,2508),[21]⟩,
  ⟨(2505,2527),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1575
