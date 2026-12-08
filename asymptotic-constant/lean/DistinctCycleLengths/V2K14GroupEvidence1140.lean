module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1140
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(129, 130), (143, 144), (149, 150), (155, 156), (133, 134), (153, 154), (157, 158), (163, 164), (165, 166), (177, 178), (161, 162), (145, 146)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1196),[2]⟩,
  ⟨(1216,1224),[14]⟩,
  ⟨(1220,1228),[3]⟩,
  ⟨(1240,1248),[8]⟩,
  ⟨(1414,1424),[0]⟩,
  ⟨(1446,1456),[7]⟩,
  ⟨(1478,1488),[21]⟩,
  ⟨(1490,1500),[1]⟩,
  ⟨(1574,1584),[5]⟩,
  ⟨(1586,1596),[25]⟩,
  ⟨(1622,1632),[19, 28]⟩,
  ⟨(1788,1800),[6]⟩,
  ⟨(1840,1852),[17]⟩,
  ⟨(1844,1856),[22]⟩,
  ⟨(1848,1860),[9]⟩,
  ⟨(2058,2072),[15]⟩,
  ⟨(2102,2116),[10]⟩,
  ⟨(2118,2132),[4]⟩,
  ⟨(2134,2148),[16, 24]⟩,
  ⟨(2150,2164),[11]⟩,
  ⟨(2166,2180),[18]⟩,
  ⟨(2186,2200),[13]⟩,
  ⟨(2408,2424),[20]⟩,
  ⟨(2448,2464),[12]⟩,
  ⟨(2452,2468),[23]⟩,
  ⟨(2456,2472),[27]⟩,
  ⟨(2468,2484),[26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1140
