module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1052
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(327, 325), (279, 280), (336, 337), (339, 348), (318, 316), (286, 284), (327, 327), (271, 271), (271, 270), (338, 335), (302, 299), (311, 313)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1203,1207),[26]⟩,
  ⟨(1220,1226),[1]⟩,
  ⟨(1236,1239),[3]⟩,
  ⟨(1239,1247),[8]⟩,
  ⟨(1437,1441),[25]⟩,
  ⟨(1502,1508),[14]⟩,
  ⟨(1516,1518),[16]⟩,
  ⟨(1555,1556),[2]⟩,
  ⟨(1558,1564),[6]⟩,
  ⟨(1600,1607),[7]⟩,
  ⟨(1611,1616),[18]⟩,
  ⟨(1618,1619),[0]⟩,
  ⟨(1769,1770),[22]⟩,
  ⟨(1829,1835),[10]⟩,
  ⟨(1896,1907),[5]⟩,
  ⟨(1904,1910),[19]⟩,
  ⟨(2059,2063),[23]⟩,
  ⟨(2105,2108),[28]⟩,
  ⟨(2167,2169),[11]⟩,
  ⟨(2167,2172),[27]⟩,
  ⟨(2172,2177),[9]⟩,
  ⟨(2179,2181),[12]⟩,
  ⟨(2180,2186),[4]⟩,
  ⟨(2183,2186),[20]⟩,
  ⟨(2429,2438),[24]⟩,
  ⟨(2467,2476),[15]⟩,
  ⟨(2494,2498),[21]⟩,
  ⟨(2499,2504),[17]⟩,
  ⟨(2510,2511),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1052
