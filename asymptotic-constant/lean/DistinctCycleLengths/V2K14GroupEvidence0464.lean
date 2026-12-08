module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R464
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 279), (293, 294), (282, 283), (262, 263), (317, 318), (341, 342), (301, 302), (301, 302), (309, 310), (321, 322), (325, 326), (309, 310)]
def word : Nat → Nat := fun i => (masks0_72[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1201,1205),[19]⟩,
  ⟨(1213,1217),[1]⟩,
  ⟨(1220,1224),[23]⟩,
  ⟨(1225,1229),[0]⟩,
  ⟨(1424,1429),[15]⟩,
  ⟨(1440,1445),[8]⟩,
  ⟨(1483,1488),[7]⟩,
  ⟨(1499,1504),[3]⟩,
  ⟨(1522,1527),[5]⟩,
  ⟨(1554,1559),[9]⟩,
  ⟨(1597,1602),[6, 27]⟩,
  ⟨(1780,1786),[20]⟩,
  ⟨(1819,1825),[12]⟩,
  ⟨(1827,1833),[22]⟩,
  ⟨(1852,1858),[2]⟩,
  ⟨(2081,2088),[17]⟩,
  ⟨(2085,2092),[16]⟩,
  ⟨(2097,2104),[10]⟩,
  ⟨(2117,2124),[26]⟩,
  ⟨(2140,2147),[28]⟩,
  ⟨(2156,2163),[18]⟩,
  ⟨(2160,2167),[4, 25]⟩,
  ⟨(2398,2406),[14]⟩,
  ⟨(2419,2427),[13, 21]⟩,
  ⟨(2426,2434),[11]⟩,
  ⟨(2454,2462),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R464
