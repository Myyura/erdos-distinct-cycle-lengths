module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1643
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 301), (310, 321), (314, 313), (312, 310), (315, 316), (311, 307), (302, 316), (303, 313), (312, 316), (309, 302), (311, 314), (298, 295)]
def word : Nat → Nat := fun i => (masks0_58[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1220,1227),[6]⟩,
  ⟨(1225,1228),[0]⟩,
  ⟨(1226,1245),[15]⟩,
  ⟨(1235,1238),[26]⟩,
  ⟨(1539,1553),[8]⟩,
  ⟨(1541,1556),[7]⟩,
  ⟨(1541,1579),[22]⟩,
  ⟨(1544,1550),[2]⟩,
  ⟨(1546,1559),[3]⟩,
  ⟨(1548,1559),[1]⟩,
  ⟨(1552,1560),[17]⟩,
  ⟨(1558,1559),[13]⟩,
  ⟨(1837,1861),[25]⟩,
  ⟨(1852,1862),[5]⟩,
  ⟨(1852,1868),[16]⟩,
  ⟨(1855,1857),[11]⟩,
  ⟨(2141,2178),[23]⟩,
  ⟨(2146,2158),[4]⟩,
  ⟨(2150,2153),[18]⟩,
  ⟨(2150,2159),[20]⟩,
  ⟨(2151,2157),[14]⟩,
  ⟨(2152,2162),[19]⟩,
  ⟨(2157,2174),[28]⟩,
  ⟨(2161,2183),[27]⟩,
  ⟨(2457,2480),[10]⟩,
  ⟨(2469,2496),[24]⟩,
  ⟨(2476,2505),[21]⟩,
  ⟨(2480,2481),[12]⟩,
  ⟨(2487,2513),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1643
