module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R693
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 297), (279, 276), (327, 330), (279, 278), (311, 313), (315, 315), (343, 340), (303, 303), (303, 305), (271, 273), (343, 346), (327, 330)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1194),[3]⟩,
  ⟨(1220,1221),[26]⟩,
  ⟨(1220,1226),[8]⟩,
  ⟨(1228,1232),[1]⟩,
  ⟨(1469,1471),[14]⟩,
  ⟨(1475,1481),[18]⟩,
  ⟨(1547,1550),[7]⟩,
  ⟨(1551,1555),[16]⟩,
  ⟨(1591,1599),[25]⟩,
  ⟨(1599,1604),[6]⟩,
  ⟨(1603,1610),[0]⟩,
  ⟨(1619,1622),[2]⟩,
  ⟨(1826,1832),[10]⟩,
  ⟨(1834,1837),[19]⟩,
  ⟨(1862,1874),[5]⟩,
  ⟨(1869,1870),[22]⟩,
  ⟨(2084,2085),[11]⟩,
  ⟨(2113,2119),[20]⟩,
  ⟨(2133,2139),[23]⟩,
  ⟨(2137,2151),[27]⟩,
  ⟨(2141,2144),[4]⟩,
  ⟨(2153,2163),[28]⟩,
  ⟨(2165,2170),[12]⟩,
  ⟨(2185,2188),[9]⟩,
  ⟨(2440,2443),[21]⟩,
  ⟨(2460,2474),[13]⟩,
  ⟨(2484,2485),[15]⟩,
  ⟨(2532,2539),[17]⟩,
  ⟨(2540,2549),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R693
