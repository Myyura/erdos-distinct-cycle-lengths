module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R444
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 302), (338, 337), (302, 302), (248, 248), (303, 302), (275, 271), (298, 302), (294, 298), (324, 325), (248, 251), (274, 271), (284, 286)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1141,1142),[16]⟩,
  ⟨(1150,1160),[26]⟩,
  ⟨(1158,1159),[1]⟩,
  ⟨(1161,1163),[3]⟩,
  ⟨(1173,1177),[7]⟩,
  ⟨(1188,1192),[0]⟩,
  ⟨(1629,1632),[6]⟩,
  ⟨(1645,1646),[5]⟩,
  ⟨(1675,1687),[18]⟩,
  ⟨(1689,1703),[17]⟩,
  ⟨(1703,1706),[13]⟩,
  ⟨(1715,1718),[23]⟩,
  ⟨(1746,1749),[2]⟩,
  ⟨(1747,1749),[4]⟩,
  ⟨(1752,1758),[14]⟩,
  ⟨(1754,1761),[19]⟩,
  ⟨(1755,1765),[8]⟩,
  ⟨(1770,1780),[25]⟩,
  ⟨(1817,1819),[22]⟩,
  ⟨(1820,1823),[10]⟩,
  ⟨(1833,1835),[21]⟩,
  ⟨(1836,1839),[9]⟩,
  ⟨(2300,2303),[24]⟩,
  ⟨(2314,2322),[11]⟩,
  ⟨(2323,2326),[12]⟩,
  ⟨(2331,2334),[27]⟩,
  ⟨(2338,2349),[20]⟩,
  ⟨(2342,2346),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R444
