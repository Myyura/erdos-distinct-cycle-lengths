module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R460
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 281), (296, 297), (284, 285), (264, 265), (320, 321), (325, 326), (312, 313), (304, 305), (312, 313), (304, 305), (329, 330), (345, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1209,1213),[3]⟩,
  ⟨(1225,1229),[1]⟩,
  ⟨(1232,1236),[26]⟩,
  ⟨(1241,1245),[8]⟩,
  ⟨(1436,1441),[18]⟩,
  ⟨(1452,1457),[7]⟩,
  ⟨(1469,1474),[14]⟩,
  ⟨(1541,1546),[0]⟩,
  ⟨(1542,1547),[16]⟩,
  ⟨(1566,1571),[2]⟩,
  ⟨(1615,1620),[6, 25]⟩,
  ⟨(1826,1832),[10]⟩,
  ⟨(1833,1839),[22]⟩,
  ⟨(1842,1848),[5]⟩,
  ⟨(1849,1855),[19]⟩,
  ⟨(2093,2100),[11]⟩,
  ⟨(2101,2108),[20]⟩,
  ⟨(2117,2124),[9]⟩,
  ⟨(2149,2156),[27]⟩,
  ⟨(2166,2173),[12]⟩,
  ⟨(2174,2181),[28]⟩,
  ⟨(2182,2189),[4, 23]⟩,
  ⟨(2434,2442),[21]⟩,
  ⟨(2443,2451),[13, 17]⟩,
  ⟨(2450,2458),[15]⟩,
  ⟨(2466,2474),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R460
