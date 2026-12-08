module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R840
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 295), (275, 270), (313, 306), (294, 289), (307, 303), (309, 308), (356, 353), (267, 262), (300, 298), (291, 287), (333, 330), (351, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1188),[3]⟩,
  ⟨(1198,1214),[1]⟩,
  ⟨(1200,1214),[26]⟩,
  ⟨(1236,1252),[8]⟩,
  ⟨(1424,1444),[14]⟩,
  ⟨(1439,1464),[18]⟩,
  ⟨(1492,1510),[16]⟩,
  ⟨(1541,1562),[7]⟩,
  ⟨(1544,1560),[25]⟩,
  ⟨(1603,1626),[0]⟩,
  ⟨(1605,1628),[2]⟩,
  ⟨(1624,1640),[6]⟩,
  ⟨(1797,1820),[22]⟩,
  ⟨(1828,1852),[10]⟩,
  ⟨(1829,1852),[5]⟩,
  ⟨(1840,1866),[19]⟩,
  ⟨(2047,2080),[20]⟩,
  ⟨(2082,2108),[23]⟩,
  ⟨(2097,2128),[27]⟩,
  ⟨(2099,2130),[28]⟩,
  ⟨(2100,2124),[11]⟩,
  ⟨(2149,2178),[9]⟩,
  ⟨(2162,2188),[4]⟩,
  ⟨(2168,2190),[12]⟩,
  ⟨(2432,2466),[21]⟩,
  ⟨(2437,2472),[15]⟩,
  ⟨(2455,2484),[24]⟩,
  ⟨(2459,2490),[13]⟩,
  ⟨(2489,2522),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R840
