module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1278
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(310, 305), (292, 287), (255, 261), (329, 370), (336, 321), (290, 298), (292, 287), (297, 294), (315, 310), (291, 286), (337, 320), (329, 312)]
def word : Nat → Nat := fun i => (masks0_79[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1193),[26]⟩,
  ⟨(1199,1229),[3]⟩,
  ⟨(1223,1248),[0]⟩,
  ⟨(1229,1273),[10]⟩,
  ⟨(1415,1427),[18]⟩,
  ⟨(1443,1444),[7]⟩,
  ⟨(1468,1490),[14]⟩,
  ⟨(1478,1503),[2]⟩,
  ⟨(1558,1580),[1]⟩,
  ⟨(1583,1584),[15]⟩,
  ⟨(1583,1595),[5]⟩,
  ⟨(1614,1615),[24]⟩,
  ⟨(1797,1836),[21]⟩,
  ⟨(1815,1840),[22]⟩,
  ⟨(1832,1837),[4]⟩,
  ⟨(1838,1853),[9]⟩,
  ⟨(2068,2089),[11]⟩,
  ⟨(2070,2116),[28]⟩,
  ⟨(2103,2148),[6]⟩,
  ⟨(2123,2179),[25]⟩,
  ⟨(2140,2141),[19]⟩,
  ⟨(2157,2169),[8]⟩,
  ⟨(2171,2172),[27]⟩,
  ⟨(2182,2184),[12]⟩,
  ⟨(2401,2421),[20]⟩,
  ⟨(2424,2483),[17]⟩,
  ⟨(2428,2438),[16]⟩,
  ⟨(2442,2447),[13]⟩,
  ⟨(2443,2453),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1278
