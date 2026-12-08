module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1574
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 311), (285, 286), (291, 294), (282, 285), (290, 291), (282, 284), (282, 285), (271, 271), (294, 295), (297, 298), (287, 288), (319, 320)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1129,1135),[22]⟩,
  ⟨(1141,1149),[1]⟩,
  ⟨(1149,1153),[14]⟩,
  ⟨(1155,1162),[3]⟩,
  ⟨(1197,1201),[13]⟩,
  ⟨(1211,1216),[0]⟩,
  ⟨(1706,1714),[23]⟩,
  ⟨(1720,1729),[25]⟩,
  ⟨(1726,1732),[16]⟩,
  ⟨(1734,1743),[18]⟩,
  ⟨(1735,1744),[17]⟩,
  ⟨(1736,1746),[6]⟩,
  ⟨(1738,1746),[21]⟩,
  ⟨(1738,1747),[15]⟩,
  ⟨(1741,1749),[19]⟩,
  ⟨(1749,1755),[8]⟩,
  ⟨(1757,1768),[10]⟩,
  ⟨(1758,1767),[9]⟩,
  ⟨(1764,1774),[11]⟩,
  ⟨(1770,1777),[12]⟩,
  ⟨(1772,1783),[2]⟩,
  ⟨(1784,1790),[4]⟩,
  ⟨(2297,2308),[27]⟩,
  ⟨(2311,2322),[20]⟩,
  ⟨(2325,2340),[7]⟩,
  ⟨(2337,2348),[24]⟩,
  ⟨(2345,2357),[5]⟩,
  ⟨(2349,2357),[26]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1574
