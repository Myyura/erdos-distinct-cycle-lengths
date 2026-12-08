module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1488
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(369, 355), (245, 255), (262, 248), (336, 341), (322, 330), (311, 317), (327, 332), (295, 286), (324, 331), (307, 288), (320, 351), (266, 284)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1217,1219),[0]⟩,
  ⟨(1220,1255),[6]⟩,
  ⟨(1222,1237),[26]⟩,
  ⟨(1237,1245),[15]⟩,
  ⟨(1404,1455),[2]⟩,
  ⟨(1440,1452),[3]⟩,
  ⟨(1452,1453),[22]⟩,
  ⟨(1567,1608),[1]⟩,
  ⟨(1575,1618),[8]⟩,
  ⟨(1584,1625),[17]⟩,
  ⟨(1607,1618),[7]⟩,
  ⟨(1609,1641),[13]⟩,
  ⟨(1726,1744),[16]⟩,
  ⟨(1843,1901),[25]⟩,
  ⟨(1887,1892),[11]⟩,
  ⟨(1904,1907),[5]⟩,
  ⟨(2019,2043),[28]⟩,
  ⟨(2147,2161),[4]⟩,
  ⟨(2148,2173),[23]⟩,
  ⟨(2159,2182),[18]⟩,
  ⟨(2164,2178),[20]⟩,
  ⟨(2167,2207),[19]⟩,
  ⟨(2182,2196),[27]⟩,
  ⟨(2184,2198),[14]⟩,
  ⟨(2373,2394),[12]⟩,
  ⟨(2414,2431),[21]⟩,
  ⟨(2447,2505),[9]⟩,
  ⟨(2498,2566),[10]⟩,
  ⟨(2530,2550),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1488
