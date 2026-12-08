module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1073
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 292), (292, 288), (316, 320), (283, 282), (306, 308), (292, 292), (356, 352), (256, 256), (295, 298), (311, 314), (332, 336), (316, 320)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1208),[8]⟩,
  ⟨(1211,1214),[3]⟩,
  ⟨(1218,1220),[26]⟩,
  ⟨(1224,1244),[1]⟩,
  ⟨(1410,1437),[14]⟩,
  ⟨(1464,1480),[18]⟩,
  ⟨(1469,1474),[16]⟩,
  ⟨(1491,1502),[25]⟩,
  ⟨(1544,1564),[7]⟩,
  ⟨(1592,1608),[0]⟩,
  ⟨(1607,1614),[6]⟩,
  ⟨(1612,1616),[2]⟩,
  ⟨(1806,1807),[22]⟩,
  ⟨(1816,1832),[10]⟩,
  ⟨(1828,1832),[19]⟩,
  ⟨(1862,1871),[5]⟩,
  ⟨(2054,2071),[23]⟩,
  ⟨(2096,2104),[20]⟩,
  ⟨(2108,2114),[27]⟩,
  ⟨(2118,2132),[28]⟩,
  ⟨(2118,2143),[11]⟩,
  ⟨(2166,2187),[4]⟩,
  ⟨(2175,2182),[12]⟩,
  ⟨(2180,2184),[9]⟩,
  ⟨(2417,2418),[15]⟩,
  ⟨(2440,2460),[21]⟩,
  ⟨(2450,2465),[17]⟩,
  ⟨(2454,2459),[13]⟩,
  ⟨(2454,2467),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1073
