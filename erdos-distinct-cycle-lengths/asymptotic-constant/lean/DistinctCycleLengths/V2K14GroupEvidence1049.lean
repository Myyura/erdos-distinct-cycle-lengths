module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1049
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(256, 257), (320, 309), (284, 285), (264, 265), (320, 321), (325, 326), (312, 313), (304, 305), (300, 301), (304, 305), (341, 342), (345, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1220,1224),[26]⟩,
  ⟨(1225,1233),[3]⟩,
  ⟨(1229,1233),[8]⟩,
  ⟨(1229,1237),[1]⟩,
  ⟨(1412,1417),[18]⟩,
  ⟨(1416,1421),[7]⟩,
  ⟨(1462,1469),[14]⟩,
  ⟨(1517,1522),[0]⟩,
  ⟨(1554,1559),[16]⟩,
  ⟨(1595,1602),[2]⟩,
  ⟨(1615,1620),[25]⟩,
  ⟨(1627,1632),[6]⟩,
  ⟨(1820,1826),[10]⟩,
  ⟨(1830,1836),[5]⟩,
  ⟨(1839,1845),[22]⟩,
  ⟨(1849,1855),[19]⟩,
  ⟨(2076,2081),[11]⟩,
  ⟨(2113,2120),[27]⟩,
  ⟨(2132,2137),[20]⟩,
  ⟨(2136,2141),[9]⟩,
  ⟨(2165,2170),[23]⟩,
  ⟨(2166,2173),[12]⟩,
  ⟨(2177,2182),[4]⟩,
  ⟨(2193,2198),[28]⟩,
  ⟨(2419,2427),[13]⟩,
  ⟨(2431,2439),[17]⟩,
  ⟨(2442,2446),[21]⟩,
  ⟨(2442,2450),[24]⟩,
  ⟨(2470,2474),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1049
