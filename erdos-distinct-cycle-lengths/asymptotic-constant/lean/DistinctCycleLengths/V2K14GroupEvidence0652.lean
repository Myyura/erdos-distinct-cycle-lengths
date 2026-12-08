module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R652
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(257, 252), (268, 268), (325, 325), (290, 288), (321, 317), (350, 355), (351, 353), (218, 214), (278, 276), (329, 329), (251, 252), (342, 341)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1148,1150),[20]⟩,
  ⟨(1166,1175),[3]⟩,
  ⟨(1184,1189),[22]⟩,
  ⟨(1206,1214),[0]⟩,
  ⟨(1210,1213),[1]⟩,
  ⟨(1221,1224),[7]⟩,
  ⟨(1636,1650),[23]⟩,
  ⟨(1658,1665),[16]⟩,
  ⟨(1664,1669),[26]⟩,
  ⟨(1688,1700),[24]⟩,
  ⟨(1708,1719),[21]⟩,
  ⟨(1730,1734),[14]⟩,
  ⟨(1742,1746),[5]⟩,
  ⟨(1780,1785),[8]⟩,
  ⟨(1840,1847),[2]⟩,
  ⟨(1854,1856),[15]⟩,
  ⟨(1854,1860),[10]⟩,
  ⟨(1856,1859),[18]⟩,
  ⟨(1866,1868),[6]⟩,
  ⟨(1868,1875),[4]⟩,
  ⟨(1901,1906),[13]⟩,
  ⟨(1906,1910),[11]⟩,
  ⟨(2220,2233),[27]⟩,
  ⟨(2360,2365),[17]⟩,
  ⟨(2370,2380),[25]⟩,
  ⟨(2414,2418),[9]⟩,
  ⟨(2430,2431),[12]⟩,
  ⟨(2486,2493),[19]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R652
