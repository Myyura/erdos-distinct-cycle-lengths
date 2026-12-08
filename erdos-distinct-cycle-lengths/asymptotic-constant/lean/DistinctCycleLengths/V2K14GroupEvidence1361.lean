module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1361
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(343, 346), (298, 302), (333, 335), (296, 296), (269, 271), (311, 314), (325, 327), (302, 298), (325, 324), (259, 257), (322, 323), (336, 333)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1201,1208),[3]⟩,
  ⟨(1206,1211),[26]⟩,
  ⟨(1224,1226),[8]⟩,
  ⟨(1232,1242),[1]⟩,
  ⟨(1500,1502),[16]⟩,
  ⟨(1532,1533),[18]⟩,
  ⟨(1550,1556),[14]⟩,
  ⟨(1553,1554),[6]⟩,
  ⟨(1592,1596),[25]⟩,
  ⟨(1606,1612),[0]⟩,
  ⟨(1614,1620),[2]⟩,
  ⟨(1622,1628),[7]⟩,
  ⟨(1782,1787),[19]⟩,
  ⟨(1837,1846),[5]⟩,
  ⟨(1894,1900),[22]⟩,
  ⟨(1920,1924),[10]⟩,
  ⟨(2079,2082),[20]⟩,
  ⟨(2107,2112),[12]⟩,
  ⟨(2141,2150),[4]⟩,
  ⟨(2157,2166),[11]⟩,
  ⟨(2164,2167),[27]⟩,
  ⟨(2168,2178),[9]⟩,
  ⟨(2172,2175),[28]⟩,
  ⟨(2184,2188),[23]⟩,
  ⟨(2470,2476),[15]⟩,
  ⟨(2481,2482),[21]⟩,
  ⟨(2525,2528),[13]⟩,
  ⟨(2530,2538),[24]⟩,
  ⟨(2568,2572),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1361
