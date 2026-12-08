module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R58
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(164, 162), (140, 141), (168, 170), (164, 161), (148, 145), (144, 141), (176, 176), (136, 136), (136, 135), (158, 154), (152, 148), (156, 158)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1208),[1]⟩,
  ⟨(1198,1208),[8]⟩,
  ⟨(1202,1212),[26]⟩,
  ⟨(1212,1220),[3]⟩,
  ⟨(1436,1448),[25]⟩,
  ⟨(1462,1488),[16]⟩,
  ⟨(1482,1496),[14]⟩,
  ⟨(1554,1572),[6]⟩,
  ⟨(1566,1580),[18]⟩,
  ⟨(1584,1586),[2]⟩,
  ⟨(1608,1616),[7]⟩,
  ⟨(1622,1624),[0]⟩,
  ⟨(1798,1800),[22]⟩,
  ⟨(1810,1824),[10]⟩,
  ⟨(1840,1868),[5]⟩,
  ⟨(1860,1876),[19]⟩,
  ⟨(2036,2048),[23]⟩,
  ⟨(2084,2092),[28]⟩,
  ⟨(2110,2132),[20]⟩,
  ⟨(2120,2132),[27]⟩,
  ⟨(2120,2156),[12]⟩,
  ⟨(2140,2164),[11]⟩,
  ⟨(2152,2168),[9]⟩,
  ⟨(2154,2172),[4]⟩,
  ⟨(2426,2448),[24]⟩,
  ⟨(2456,2464),[15]⟩,
  ⟨(2458,2484),[13]⟩,
  ⟨(2472,2492),[21]⟩,
  ⟨(2504,2520),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R58
