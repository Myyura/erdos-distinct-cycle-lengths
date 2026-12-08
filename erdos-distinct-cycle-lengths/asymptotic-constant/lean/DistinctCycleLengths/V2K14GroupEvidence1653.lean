module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1653
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 288), (287, 289), (278, 286), (277, 274), (324, 322), (296, 295), (341, 340), (288, 286), (287, 282), (325, 323), (304, 310), (300, 302)]
def word : Nat → Nat := fun i => (masks0_42[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1206),[1]⟩,
  ⟨(1203,1212),[22]⟩,
  ⟨(1205,1214),[19]⟩,
  ⟨(1206,1217),[0]⟩,
  ⟨(1425,1432),[8]⟩,
  ⟨(1431,1432),[15]⟩,
  ⟨(1473,1475),[7]⟩,
  ⟨(1490,1492),[10]⟩,
  ⟨(1490,1503),[5]⟩,
  ⟨(1503,1504),[28]⟩,
  ⟨(1515,1517),[3]⟩,
  ⟨(1566,1570),[6]⟩,
  ⟨(1736,1740),[23]⟩,
  ⟨(1755,1767),[20]⟩,
  ⟨(1836,1850),[11]⟩,
  ⟨(1839,1851),[2]⟩,
  ⟨(2054,2062),[17]⟩,
  ⟨(2063,2071),[16]⟩,
  ⟨(2085,2089),[26]⟩,
  ⟨(2098,2103),[9]⟩,
  ⟨(2110,2116),[27]⟩,
  ⟨(2129,2130),[18]⟩,
  ⟨(2130,2135),[25]⟩,
  ⟨(2147,2156),[4]⟩,
  ⟨(2359,2363),[14]⟩,
  ⟨(2369,2374),[24]⟩,
  ⟨(2373,2374),[12]⟩,
  ⟨(2391,2398),[13]⟩,
  ⟨(2405,2412),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1653
