module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R659
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(326, 325), (280, 280), (337, 337), (325, 325), (293, 292), (285, 284), (351, 351), (271, 271), (271, 270), (312, 311), (300, 299), (312, 312)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1199),[1]⟩,
  ⟨(1199,1201),[8]⟩,
  ⟨(1203,1205),[26]⟩,
  ⟨(1212,1214),[3]⟩,
  ⟨(1436,1439),[25]⟩,
  ⟨(1471,1474),[16]⟩,
  ⟨(1485,1487),[14]⟩,
  ⟨(1557,1560),[6]⟩,
  ⟨(1569,1571),[18]⟩,
  ⟨(1579,1580),[2]⟩,
  ⟨(1608,1610),[7]⟩,
  ⟨(1617,1619),[0]⟩,
  ⟨(1793,1795),[22]⟩,
  ⟨(1811,1814),[10]⟩,
  ⟨(1848,1853),[5]⟩,
  ⟨(1862,1864),[19]⟩,
  ⟨(2034,2038),[23]⟩,
  ⟨(2080,2083),[28]⟩,
  ⟨(2115,2118),[20]⟩,
  ⟨(2118,2122),[27]⟩,
  ⟨(2132,2137),[12]⟩,
  ⟨(2146,2150),[11]⟩,
  ⟨(2154,2157),[9]⟩,
  ⟨(2155,2159),[4]⟩,
  ⟨(2429,2434),[24]⟩,
  ⟨(2452,2454),[15]⟩,
  ⟨(2463,2468),[13]⟩,
  ⟨(2474,2477),[21]⟩,
  ⟨(2504,2507),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R659
