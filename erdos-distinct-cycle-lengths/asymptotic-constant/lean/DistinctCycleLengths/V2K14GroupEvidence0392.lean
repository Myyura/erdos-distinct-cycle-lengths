module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R392
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 293), (269, 268), (342, 342), (321, 319), (299, 299), (294, 293), (325, 327), (310, 309), (274, 272), (311, 311), (305, 305), (315, 317)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1165,1167),[1]⟩,
  ⟨(1207,1209),[8]⟩,
  ⟨(1214,1216),[3]⟩,
  ⟨(1219,1220),[26]⟩,
  ⟨(1482,1488),[14]⟩,
  ⟨(1496,1498),[25]⟩,
  ⟨(1525,1529),[16]⟩,
  ⟨(1550,1553),[6]⟩,
  ⟨(1553,1556),[7]⟩,
  ⟨(1556,1559),[2]⟩,
  ⟨(1574,1578),[18]⟩,
  ⟨(1575,1578),[0]⟩,
  ⟨(1774,1778),[10]⟩,
  ⟨(1811,1814),[22]⟩,
  ⟨(1843,1845),[5]⟩,
  ⟨(1881,1882),[19]⟩,
  ⟨(2051,2055),[23]⟩,
  ⟨(2083,2088),[11]⟩,
  ⟨(2107,2108),[4]⟩,
  ⟨(2124,2126),[28]⟩,
  ⟨(2126,2129),[12]⟩,
  ⟨(2132,2135),[9]⟩,
  ⟨(2143,2145),[27]⟩,
  ⟨(2153,2157),[20]⟩,
  ⟨(2440,2443),[24]⟩,
  ⟨(2449,2450),[21]⟩,
  ⟨(2452,2456),[13]⟩,
  ⟨(2474,2475),[15]⟩,
  ⟨(2505,2506),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R392
