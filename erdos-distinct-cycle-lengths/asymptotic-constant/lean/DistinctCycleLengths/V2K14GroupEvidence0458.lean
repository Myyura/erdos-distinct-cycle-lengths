module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R458
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(335, 333), (327, 324), (335, 333), (273, 277), (280, 282), (303, 300), (324, 325), (256, 257), (356, 359), (236, 237), (295, 293), (319, 317)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1178),[26]⟩,
  ⟨(1194,1201),[3]⟩,
  ⟨(1228,1235),[8]⟩,
  ⟨(1232,1237),[1]⟩,
  ⟨(1407,1409),[16]⟩,
  ⟨(1435,1437),[18]⟩,
  ⟨(1472,1477),[6]⟩,
  ⟨(1491,1494),[14]⟩,
  ⟨(1526,1529),[25]⟩,
  ⟨(1590,1593),[0]⟩,
  ⟨(1592,1600),[2]⟩,
  ⟨(1623,1627),[7]⟩,
  ⟨(1688,1695),[19]⟩,
  ⟨(1778,1784),[5]⟩,
  ⟨(1898,1901),[22]⟩,
  ⟨(1903,1905),[10]⟩,
  ⟨(2002,2003),[20]⟩,
  ⟨(2067,2073),[12]⟩,
  ⟨(2117,2118),[27]⟩,
  ⟨(2118,2124),[4]⟩,
  ⟨(2120,2124),[28]⟩,
  ⟨(2154,2155),[11]⟩,
  ⟨(2172,2176),[23]⟩,
  ⟨(2190,2193),[9]⟩,
  ⟨(2363,2365),[21]⟩,
  ⟨(2415,2417),[15]⟩,
  ⟨(2435,2440),[17]⟩,
  ⟨(2449,2452),[13]⟩,
  ⟨(2482,2484),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R458
