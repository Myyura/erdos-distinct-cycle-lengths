module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R973
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 277), (310, 305), (255, 261), (297, 294), (315, 310), (329, 370), (302, 297), (342, 315), (291, 286), (329, 312), (331, 326), (290, 298)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1193),[8]⟩,
  ⟨(1210,1264),[26]⟩,
  ⟨(1218,1238),[1]⟩,
  ⟨(1223,1248),[3]⟩,
  ⟨(1415,1427),[7]⟩,
  ⟨(1443,1444),[0]⟩,
  ⟨(1459,1505),[18]⟩,
  ⟨(1487,1488),[2]⟩,
  ⟨(1560,1561),[14]⟩,
  ⟨(1581,1603),[6]⟩,
  ⟨(1583,1595),[25]⟩,
  ⟨(1614,1615),[16]⟩,
  ⟨(1786,1801),[10]⟩,
  ⟨(1826,1875),[19]⟩,
  ⟨(1829,1834),[22]⟩,
  ⟨(1841,1856),[5]⟩,
  ⟨(2059,2104),[27]⟩,
  ⟨(2079,2101),[9]⟩,
  ⟨(2103,2148),[28]⟩,
  ⟨(2123,2179),[20]⟩,
  ⟨(2140,2141),[11]⟩,
  ⟨(2157,2169),[4]⟩,
  ⟨(2159,2161),[23]⟩,
  ⟨(2194,2195),[12]⟩,
  ⟨(2404,2424),[13]⟩,
  ⟨(2424,2483),[21]⟩,
  ⟨(2428,2438),[17]⟩,
  ⟨(2440,2450),[15]⟩,
  ⟨(2442,2447),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R973
