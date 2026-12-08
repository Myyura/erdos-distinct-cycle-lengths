module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1517
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(255, 273), (357, 307), (280, 262), (279, 275), (164, 155), (289, 272), (289, 286), (352, 317), (324, 384), (321, 363), (258, 271), (306, 305)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(897,964),[14]⟩,
  ⟨(903,1018),[13]⟩,
  ⟨(1115,1120),[0]⟩,
  ⟨(1134,1142),[2]⟩,
  ⟨(1380,1414),[7]⟩,
  ⟨(1396,1405),[17]⟩,
  ⟨(1466,1574),[15]⟩,
  ⟨(1529,1610),[12]⟩,
  ⟨(1630,1669),[5]⟩,
  ⟨(1639,1650),[1]⟩,
  ⟨(1659,1665),[3]⟩,
  ⟨(1663,1664),[21]⟩,
  ⟨(1666,1688),[23]⟩,
  ⟨(1678,1717),[4]⟩,
  ⟨(1708,1714),[22]⟩,
  ⟨(1913,1919),[19]⟩,
  ⟨(1926,1951),[9]⟩,
  ⟨(1958,1969),[20]⟩,
  ⟨(1961,1967),[18]⟩,
  ⟨(1970,1978),[10]⟩,
  ⟨(1971,1974),[8]⟩,
  ⟨(1990,2104),[16]⟩,
  ⟨(2037,2115),[11]⟩,
  ⟨(2221,2229),[6]⟩,
  ⟨(2228,2253),[24]⟩,
  ⟨(2466,2491),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1517
