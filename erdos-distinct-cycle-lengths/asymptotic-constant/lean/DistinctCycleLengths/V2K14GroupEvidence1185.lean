module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1185
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(331, 305), (255, 256), (336, 361), (291, 314), (318, 316), (284, 282), (327, 327), (271, 269), (255, 254), (336, 343), (302, 299), (311, 313)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1175,1197),[8]⟩,
  ⟨(1176,1206),[1]⟩,
  ⟨(1189,1193),[26]⟩,
  ⟨(1211,1242),[3]⟩,
  ⟨(1417,1423),[25]⟩,
  ⟨(1426,1432),[14]⟩,
  ⟨(1466,1480),[16]⟩,
  ⟨(1531,1556),[2]⟩,
  ⟨(1540,1561),[7]⟩,
  ⟨(1560,1564),[6]⟩,
  ⟨(1565,1592),[18]⟩,
  ⟨(1622,1623),[0]⟩,
  ⟨(1728,1749),[22]⟩,
  ⟨(1741,1745),[10]⟩,
  ⟨(1854,1882),[19]⟩,
  ⟨(1906,1907),[5]⟩,
  ⟨(1995,2025),[23]⟩,
  ⟨(2066,2095),[28]⟩,
  ⟨(2079,2081),[11]⟩,
  ⟨(2084,2127),[9]⟩,
  ⟨(2109,2158),[20]⟩,
  ⟨(2113,2135),[12]⟩,
  ⟨(2142,2162),[4]⟩,
  ⟨(2158,2161),[27]⟩,
  ⟨(2393,2438),[15]⟩,
  ⟨(2413,2424),[24]⟩,
  ⟨(2424,2426),[21]⟩,
  ⟨(2446,2471),[13]⟩,
  ⟨(2453,2470),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1185
