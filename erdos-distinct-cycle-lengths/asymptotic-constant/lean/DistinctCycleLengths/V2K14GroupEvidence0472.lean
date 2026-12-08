module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R472
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 277), (288, 288), (319, 315), (309, 306), (264, 264), (329, 328), (323, 321), (326, 327), (268, 270), (265, 269), (353, 357), (327, 323)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1163,1168),[8]⟩,
  ⟨(1178,1186),[1]⟩,
  ⟨(1182,1187),[26]⟩,
  ⟨(1200,1201),[3]⟩,
  ⟨(1489,1492),[7]⟩,
  ⟨(1492,1494),[18]⟩,
  ⟨(1500,1506),[0]⟩,
  ⟨(1525,1526),[14]⟩,
  ⟨(1581,1582),[16]⟩,
  ⟨(1597,1598),[6]⟩,
  ⟨(1603,1605),[25]⟩,
  ⟨(1604,1610),[2]⟩,
  ⟨(1803,1810),[5]⟩,
  ⟨(1810,1814),[19]⟩,
  ⟨(1818,1821),[10]⟩,
  ⟨(1849,1853),[22]⟩,
  ⟨(2042,2045),[27]⟩,
  ⟨(2055,2059),[11]⟩,
  ⟨(2069,2070),[4]⟩,
  ⟨(2075,2077),[23]⟩,
  ⟨(2111,2115),[12]⟩,
  ⟨(2121,2124),[9]⟩,
  ⟨(2124,2126),[20]⟩,
  ⟨(2146,2149),[28]⟩,
  ⟨(2443,2445),[13]⟩,
  ⟨(2455,2459),[24]⟩,
  ⟨(2464,2468),[21]⟩,
  ⟨(2472,2485),[15]⟩,
  ⟨(2554,2559),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R472
