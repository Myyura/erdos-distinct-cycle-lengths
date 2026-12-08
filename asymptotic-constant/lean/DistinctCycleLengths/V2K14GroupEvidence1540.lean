module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1540
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(233, 231), (285, 281), (323, 325), (338, 333), (258, 252), (321, 327), (294, 291), (263, 264), (298, 294), (290, 281), (333, 333), (334, 337)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1145,1148),[0]⟩,
  ⟨(1170,1188),[7]⟩,
  ⟨(1176,1185),[26]⟩,
  ⟨(1178,1189),[1]⟩,
  ⟨(1211,1215),[16]⟩,
  ⟨(1214,1219),[3]⟩,
  ⟨(1647,1665),[25]⟩,
  ⟨(1649,1658),[21]⟩,
  ⟨(1682,1701),[9]⟩,
  ⟨(1709,1721),[4]⟩,
  ⟨(1725,1741),[17]⟩,
  ⟨(1727,1734),[14]⟩,
  ⟨(1758,1777),[18]⟩,
  ⟨(1775,1788),[19]⟩,
  ⟨(1803,1811),[23]⟩,
  ⟨(1811,1820),[8]⟩,
  ⟨(1824,1828),[22]⟩,
  ⟨(1830,1838),[5]⟩,
  ⟨(1861,1867),[10]⟩,
  ⟨(1861,1871),[2]⟩,
  ⟨(1863,1870),[13]⟩,
  ⟨(1863,1874),[6]⟩,
  ⟨(2270,2290),[20]⟩,
  ⟨(2334,2350),[12]⟩,
  ⟨(2363,2388),[27]⟩,
  ⟨(2375,2393),[11]⟩,
  ⟨(2410,2416),[15]⟩,
  ⟨(2443,2444),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1540
