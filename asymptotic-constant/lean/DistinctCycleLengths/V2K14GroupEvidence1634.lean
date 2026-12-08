module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1634
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(285, 280), (299, 313), (279, 266), (263, 273), (306, 323), (328, 328), (312, 321), (311, 312), (308, 303), (293, 301), (340, 344), (340, 323)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1199,1208),[3]⟩,
  ⟨(1217,1222),[8]⟩,
  ⟨(1224,1237),[26]⟩,
  ⟨(1230,1260),[1]⟩,
  ⟨(1431,1432),[18]⟩,
  ⟨(1443,1447),[7]⟩,
  ⟨(1486,1506),[14]⟩,
  ⟨(1513,1522),[0]⟩,
  ⟨(1548,1580),[16]⟩,
  ⟨(1567,1570),[2]⟩,
  ⟨(1610,1627),[25]⟩,
  ⟨(1613,1617),[6]⟩,
  ⟨(1825,1853),[19]⟩,
  ⟨(1831,1842),[5]⟩,
  ⟨(1835,1836),[10]⟩,
  ⟨(1837,1843),[22]⟩,
  ⟨(2088,2119),[11]⟩,
  ⟨(2091,2132),[20]⟩,
  ⟨(2107,2143),[9]⟩,
  ⟨(2108,2122),[27]⟩,
  ⟨(2150,2193),[12]⟩,
  ⟨(2162,2170),[28]⟩,
  ⟨(2163,2189),[4]⟩,
  ⟨(2177,2182),[23]⟩,
  ⟨(2418,2436),[13]⟩,
  ⟨(2438,2459),[15]⟩,
  ⟨(2443,2467),[21]⟩,
  ⟨(2447,2458),[17]⟩,
  ⟨(2469,2477),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1634
