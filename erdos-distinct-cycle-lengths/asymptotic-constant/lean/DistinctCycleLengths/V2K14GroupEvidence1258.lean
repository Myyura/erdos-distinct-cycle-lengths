module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1258
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (345, 370), (345, 370), (340, 311), (345, 321), (312, 312), (302, 302), (276, 277), (276, 277), (276, 277), (240, 229), (276, 282)]
def word : Nat → Nat := fun i => (masks0_63[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(909,961),[14]⟩,
  ⟨(930,969),[1]⟩,
  ⟨(1104,1113),[24]⟩,
  ⟨(1125,1130),[2]⟩,
  ⟨(1406,1408),[3]⟩,
  ⟨(1408,1411),[7]⟩,
  ⟨(1468,1513),[12]⟩,
  ⟨(1580,1636),[0]⟩,
  ⟨(1637,1646),[5]⟩,
  ⟨(1637,1651),[9]⟩,
  ⟨(1674,1682),[25]⟩,
  ⟨(1675,1677),[15]⟩,
  ⟨(1677,1680),[8]⟩,
  ⟨(1692,1695),[19]⟩,
  ⟨(1692,1700),[4]⟩,
  ⟨(1904,1917),[17]⟩,
  ⟨(1909,1917),[10]⟩,
  ⟨(1924,1932),[21]⟩,
  ⟨(1929,1932),[6]⟩,
  ⟨(1958,1967),[20]⟩,
  ⟨(1963,1967),[16]⟩,
  ⟨(2029,2091),[13]⟩,
  ⟨(2132,2185),[23]⟩,
  ⟨(2196,2198),[22]⟩,
  ⟨(2196,2203),[18]⟩,
  ⟨(2540,2541),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1258
