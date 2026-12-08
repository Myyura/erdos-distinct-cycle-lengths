module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1262
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(145, 150), (334, 335), (346, 347), (351, 346), (366, 356), (275, 275), (294, 290), (272, 273), (253, 252), (289, 290), (253, 254), (289, 290)]
def word : Nat → Nat := fun i => (masks0_70[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(933,936),[1]⟩,
  ⟨(954,970),[7]⟩,
  ⟨(1103,1105),[24]⟩,
  ⟨(1109,1111),[5]⟩,
  ⟨(1406,1408),[12]⟩,
  ⟨(1406,1409),[0]⟩,
  ⟨(1537,1538),[3]⟩,
  ⟨(1555,1567),[17]⟩,
  ⟨(1634,1636),[22]⟩,
  ⟨(1647,1648),[8]⟩,
  ⟨(1648,1649),[14]⟩,
  ⟨(1666,1669),[16]⟩,
  ⟨(1668,1676),[19]⟩,
  ⟨(1672,1674),[2]⟩,
  ⟨(1723,1729),[4]⟩,
  ⟨(1910,1917),[21]⟩,
  ⟨(1912,1914),[9]⟩,
  ⟨(1931,1934),[23]⟩,
  ⟨(1931,1935),[18]⟩,
  ⟨(1965,1967),[10]⟩,
  ⟨(1965,1970),[6]⟩,
  ⟨(2062,2063),[20]⟩,
  ⟨(2084,2100),[15]⟩,
  ⟨(2197,2199),[25]⟩,
  ⟨(2207,2208),[11]⟩,
  ⟨(2512,2527),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1262
