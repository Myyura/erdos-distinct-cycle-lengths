module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R428
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(347, 344), (260, 261), (350, 352), (331, 328), (293, 295), (282, 279), (300, 299), (259, 258), (294, 297), (309, 311), (348, 347), (318, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1162,1165),[26]⟩,
  ⟨(1201,1203),[3]⟩,
  ⟨(1236,1242),[8]⟩,
  ⟨(1247,1248),[1]⟩,
  ⟨(1470,1479),[14]⟩,
  ⟨(1501,1503),[25]⟩,
  ⟨(1507,1513),[16]⟩,
  ⟨(1557,1558),[6]⟩,
  ⟨(1576,1581),[2]⟩,
  ⟨(1593,1596),[18]⟩,
  ⟨(1608,1612),[0]⟩,
  ⟨(1620,1622),[7]⟩,
  ⟨(1745,1746),[22]⟩,
  ⟨(1810,1813),[19]⟩,
  ⟨(1898,1899),[10]⟩,
  ⟨(1928,1929),[5]⟩,
  ⟨(2053,2056),[23]⟩,
  ⟨(2109,2111),[4]⟩,
  ⟨(2119,2123),[11]⟩,
  ⟨(2138,2148),[28]⟩,
  ⟨(2150,2152),[20]⟩,
  ⟨(2156,2157),[12]⟩,
  ⟨(2170,2179),[27]⟩,
  ⟨(2176,2179),[9]⟩,
  ⟨(2393,2394),[15]⟩,
  ⟨(2470,2472),[21]⟩,
  ⟨(2471,2473),[24]⟩,
  ⟨(2529,2535),[17]⟩,
  ⟨(2579,2580),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R428
