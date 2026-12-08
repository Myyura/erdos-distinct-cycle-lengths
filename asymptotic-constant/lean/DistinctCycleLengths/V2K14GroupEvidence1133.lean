module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1133
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 274), (270, 273), (284, 280), (304, 308), (280, 284), (299, 298), (304, 308), (328, 318), (236, 226), (317, 323), (276, 288), (377, 373)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1150,1167),[22]⟩,
  ⟨(1164,1188),[1]⟩,
  ⟨(1170,1174),[3]⟩,
  ⟨(1173,1186),[14]⟩,
  ⟨(1206,1210),[13]⟩,
  ⟨(1211,1225),[0]⟩,
  ⟨(1643,1645),[8]⟩,
  ⟨(1675,1677),[12]⟩,
  ⟨(1687,1697),[6]⟩,
  ⟨(1719,1729),[10]⟩,
  ⟨(1722,1723),[23]⟩,
  ⟨(1728,1739),[25]⟩,
  ⟨(1738,1742),[9]⟩,
  ⟨(1742,1745),[16]⟩,
  ⟨(1801,1816),[18]⟩,
  ⟨(1818,1822),[11]⟩,
  ⟨(1825,1827),[4]⟩,
  ⟨(1829,1831),[2]⟩,
  ⟨(1836,1843),[15]⟩,
  ⟨(1839,1840),[17]⟩,
  ⟨(1901,1908),[21]⟩,
  ⟨(1904,1905),[19]⟩,
  ⟨(2295,2300),[27]⟩,
  ⟨(2350,2354),[7]⟩,
  ⟨(2365,2388),[24]⟩,
  ⟨(2372,2373),[20]⟩,
  ⟨(2379,2396),[26]⟩,
  ⟨(2431,2445),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1133
