module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R697
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (305, 305), (223, 222), (310, 309), (287, 286), (375, 374), (305, 305), (319, 318), (298, 298), (281, 281), (322, 322), (311, 310)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1182,1184),[3]⟩,
  ⟨(1202,1203),[26]⟩,
  ⟨(1203,1206),[8]⟩,
  ⟨(1217,1218),[1]⟩,
  ⟨(1427,1430),[0]⟩,
  ⟨(1434,1437),[18]⟩,
  ⟨(1438,1440),[7]⟩,
  ⟨(1464,1466),[2]⟩,
  ⟨(1592,1594),[6]⟩,
  ⟨(1609,1613),[16]⟩,
  ⟨(1610,1613),[14]⟩,
  ⟨(1622,1625),[25]⟩,
  ⟨(1789,1792),[5]⟩,
  ⟨(1809,1813),[19]⟩,
  ⟨(1822,1825),[22]⟩,
  ⟨(1848,1850),[10]⟩,
  ⟨(2019,2023),[27]⟩,
  ⟨(2043,2047),[20]⟩,
  ⟨(2047,2050),[9]⟩,
  ⟨(2056,2059),[28]⟩,
  ⟨(2165,2168),[4]⟩,
  ⟨(2175,2178),[12]⟩,
  ⟨(2176,2178),[11]⟩,
  ⟨(2195,2199),[23]⟩,
  ⟨(2420,2424),[13]⟩,
  ⟨(2429,2433),[24]⟩,
  ⟨(2429,2435),[15]⟩,
  ⟨(2454,2457),[21]⟩,
  ⟨(2464,2469),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R697
