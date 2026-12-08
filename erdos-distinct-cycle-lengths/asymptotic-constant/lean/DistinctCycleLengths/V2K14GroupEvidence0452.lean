module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R452
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(322, 323), (297, 294), (246, 249), (349, 348), (295, 291), (325, 324), (268, 270), (320, 320), (289, 293), (330, 333), (321, 325), (279, 275)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1200),[3]⟩,
  ⟨(1207,1212),[8]⟩,
  ⟨(1207,1216),[26]⟩,
  ⟨(1233,1235),[1]⟩,
  ⟨(1408,1410),[0]⟩,
  ⟨(1411,1413),[2]⟩,
  ⟨(1474,1483),[7]⟩,
  ⟨(1523,1527),[6]⟩,
  ⟨(1534,1537),[25]⟩,
  ⟨(1567,1573),[18]⟩,
  ⟨(1608,1610),[16]⟩,
  ⟨(1609,1613),[14]⟩,
  ⟨(1745,1750),[22]⟩,
  ⟨(1837,1841),[19]⟩,
  ⟨(1839,1845),[5]⟩,
  ⟨(1857,1858),[10]⟩,
  ⟨(2065,2070),[9]⟩,
  ⟨(2081,2084),[27]⟩,
  ⟨(2082,2089),[28]⟩,
  ⟨(2110,2116),[4]⟩,
  ⟨(2120,2127),[23]⟩,
  ⟨(2158,2160),[20]⟩,
  ⟨(2177,2184),[12]⟩,
  ⟨(2180,2185),[11]⟩,
  ⟨(2371,2379),[15]⟩,
  ⟨(2386,2395),[24]⟩,
  ⟨(2430,2434),[17]⟩,
  ⟨(2461,2470),[13]⟩,
  ⟨(2486,2488),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R452
