module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1370
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 272), (334, 284), (322, 316), (320, 329), (326, 328), (302, 312), (326, 308), (367, 317), (250, 268), (298, 300), (303, 333), (309, 333)]
def word : Nat → Nat := fun i => (masks0_76[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1164,1246),[10]⟩,
  ⟨(1193,1241),[26]⟩,
  ⟨(1210,1217),[3]⟩,
  ⟨(1217,1233),[1]⟩,
  ⟨(1488,1534),[7]⟩,
  ⟨(1514,1593),[14]⟩,
  ⟨(1529,1623),[18]⟩,
  ⟨(1553,1557),[0]⟩,
  ⟨(1572,1575),[23]⟩,
  ⟨(1574,1594),[2]⟩,
  ⟨(1579,1598),[4]⟩,
  ⟨(1618,1619),[16]⟩,
  ⟨(1791,1797),[8]⟩,
  ⟨(1810,1855),[22]⟩,
  ⟨(1890,1903),[5]⟩,
  ⟨(1903,1905),[21]⟩,
  ⟨(2073,2100),[11]⟩,
  ⟨(2099,2137),[9]⟩,
  ⟨(2125,2178),[13]⟩,
  ⟨(2134,2142),[27]⟩,
  ⟨(2136,2153),[25]⟩,
  ⟨(2151,2183),[28]⟩,
  ⟨(2159,2160),[6]⟩,
  ⟨(2178,2188),[20]⟩,
  ⟨(2454,2532),[19]⟩,
  ⟨(2461,2470),[12]⟩,
  ⟨(2483,2548),[24]⟩,
  ⟨(2519,2520),[17]⟩,
  ⟨(2527,2606),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1370
