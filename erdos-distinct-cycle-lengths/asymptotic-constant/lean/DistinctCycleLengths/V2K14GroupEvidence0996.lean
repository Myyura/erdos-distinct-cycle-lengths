module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R996
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 275), (340, 322), (267, 276), (272, 276), (171, 161), (272, 288), (272, 276), (330, 308), (321, 363), (340, 370), (276, 268), (295, 275)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(905,941),[14]⟩,
  ⟨(937,1001),[13]⟩,
  ⟨(1102,1105),[0]⟩,
  ⟨(1107,1115),[2]⟩,
  ⟨(1371,1410),[7]⟩,
  ⟨(1385,1391),[17]⟩,
  ⟨(1457,1504),[15]⟩,
  ⟨(1500,1572),[12]⟩,
  ⟨(1630,1659),[1]⟩,
  ⟨(1632,1671),[21]⟩,
  ⟨(1642,1652),[23]⟩,
  ⟨(1661,1671),[22]⟩,
  ⟨(1666,1680),[3]⟩,
  ⟨(1666,1685),[5]⟩,
  ⟨(1680,1685),[4]⟩,
  ⟨(1923,1941),[9]⟩,
  ⟨(1927,1946),[19]⟩,
  ⟨(1941,1942),[10]⟩,
  ⟨(1941,1946),[18]⟩,
  ⟨(1942,1960),[8]⟩,
  ⟨(1946,1956),[20]⟩,
  ⟨(2014,2029),[16]⟩,
  ⟨(2015,2124),[11]⟩,
  ⟨(2202,2203),[24]⟩,
  ⟨(2235,2237),[6]⟩,
  ⟨(2414,2479),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R996
