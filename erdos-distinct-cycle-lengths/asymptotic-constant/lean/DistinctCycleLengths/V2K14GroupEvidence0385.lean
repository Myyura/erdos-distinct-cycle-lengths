module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R385
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 287), (269, 265), (284, 285), (319, 318), (327, 326), (321, 317), (317, 314), (312, 312), (230, 228), (296, 297), (340, 340), (337, 339)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1151,1155),[26]⟩,
  ⟨(1164,1170),[3]⟩,
  ⟨(1211,1213),[8]⟩,
  ⟨(1218,1219),[1]⟩,
  ⟨(1432,1433),[7]⟩,
  ⟨(1494,1499),[18]⟩,
  ⟨(1499,1504),[14]⟩,
  ⟨(1536,1540),[25]⟩,
  ⟨(1543,1547),[2]⟩,
  ⟨(1548,1551),[0]⟩,
  ⟨(1607,1611),[6]⟩,
  ⟨(1613,1619),[16]⟩,
  ⟨(1721,1733),[22]⟩,
  ⟨(1777,1778),[10]⟩,
  ⟨(1851,1852),[5]⟩,
  ⟨(1906,1908),[19]⟩,
  ⟨(2026,2035),[11]⟩,
  ⟨(2066,2068),[28]⟩,
  ⟨(2069,2074),[27]⟩,
  ⟨(2074,2079),[23]⟩,
  ⟨(2076,2086),[9]⟩,
  ⟨(2140,2150),[12]⟩,
  ⟨(2143,2147),[20]⟩,
  ⟨(2145,2150),[4]⟩,
  ⟨(2409,2414),[24]⟩,
  ⟨(2410,2411),[13]⟩,
  ⟨(2472,2473),[21]⟩,
  ⟨(2476,2486),[15]⟩,
  ⟨(2512,2513),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R385
