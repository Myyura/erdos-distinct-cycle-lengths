module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1051
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(331, 329), (279, 280), (336, 337), (339, 338), (318, 316), (284, 282), (327, 327), (271, 269), (255, 254), (336, 343), (302, 299), (311, 313)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1193),[26]⟩,
  ⟨(1221,1223),[8]⟩,
  ⟨(1224,1230),[1]⟩,
  ⟨(1235,1242),[3]⟩,
  ⟨(1417,1423),[25]⟩,
  ⟨(1498,1504),[14]⟩,
  ⟨(1504,1514),[16]⟩,
  ⟨(1555,1556),[2]⟩,
  ⟨(1560,1564),[6]⟩,
  ⟨(1585,1588),[7]⟩,
  ⟨(1613,1616),[18]⟩,
  ⟨(1622,1623),[0]⟩,
  ⟨(1749,1752),[22]⟩,
  ⟨(1813,1817),[10]⟩,
  ⟨(1902,1906),[19]⟩,
  ⟨(1906,1907),[5]⟩,
  ⟨(2043,2049),[23]⟩,
  ⟨(2090,2095),[28]⟩,
  ⟨(2151,2153),[11]⟩,
  ⟨(2151,2156),[9]⟩,
  ⟨(2158,2161),[27]⟩,
  ⟨(2159,2161),[12]⟩,
  ⟨(2181,2182),[20]⟩,
  ⟨(2186,2190),[4]⟩,
  ⟨(2413,2424),[24]⟩,
  ⟨(2462,2465),[15]⟩,
  ⟨(2494,2495),[13]⟩,
  ⟨(2494,2501),[17]⟩,
  ⟨(2496,2498),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1051
