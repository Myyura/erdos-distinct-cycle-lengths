module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1664
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(249, 260), (341, 322), (288, 287), (270, 279), (167, 165), (272, 281), (280, 270), (343, 316), (316, 356), (329, 352), (276, 270), (290, 281)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(898,933),[14]⟩,
  ⟨(921,978),[13]⟩,
  ⟨(1097,1107),[0]⟩,
  ⟨(1102,1118),[2]⟩,
  ⟨(1382,1389),[17]⟩,
  ⟨(1384,1411),[7]⟩,
  ⟨(1485,1532),[15]⟩,
  ⟨(1487,1540),[12]⟩,
  ⟨(1635,1647),[1]⟩,
  ⟨(1635,1665),[21]⟩,
  ⟨(1636,1648),[3]⟩,
  ⟨(1652,1656),[23]⟩,
  ⟨(1658,1678),[22]⟩,
  ⟨(1673,1677),[5]⟩,
  ⟨(1677,1695),[4]⟩,
  ⟨(1899,1922),[9]⟩,
  ⟨(1905,1944),[8]⟩,
  ⟨(1924,1931),[19]⟩,
  ⟨(1931,1946),[18]⟩,
  ⟨(1944,1947),[20]⟩,
  ⟨(1951,1958),[10]⟩,
  ⟨(2004,2085),[11]⟩,
  ⟨(2025,2070),[16]⟩,
  ⟨(2194,2210),[6]⟩,
  ⟨(2205,2209),[24]⟩,
  ⟨(2439,2463),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1664
