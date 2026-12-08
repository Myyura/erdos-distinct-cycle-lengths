module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R974
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 271), (326, 323), (276, 274), (276, 274), (162, 159), (252, 274), (288, 286), (340, 342), (331, 342), (345, 342), (271, 266), (302, 273)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(936,947),[14]⟩,
  ⟨(947,950),[13]⟩,
  ⟨(1092,1135),[0]⟩,
  ⟨(1099,1113),[2]⟩,
  ⟨(1347,1372),[7]⟩,
  ⟨(1403,1411),[17]⟩,
  ⟨(1486,1520),[15]⟩,
  ⟨(1517,1518),[12]⟩,
  ⟨(1632,1638),[5]⟩,
  ⟨(1642,1662),[21]⟩,
  ⟨(1644,1645),[1]⟩,
  ⟨(1655,1678),[3]⟩,
  ⟨(1657,1699),[4]⟩,
  ⟨(1663,1664),[22]⟩,
  ⟨(1668,1669),[23]⟩,
  ⟨(1916,1930),[8]⟩,
  ⟨(1921,1935),[9]⟩,
  ⟨(1923,1956),[10]⟩,
  ⟨(1927,1928),[19]⟩,
  ⟨(1930,1948),[20]⟩,
  ⟨(1947,1994),[18]⟩,
  ⟨(2029,2039),[16]⟩,
  ⟨(2049,2063),[11]⟩,
  ⟨(2182,2215),[6]⟩,
  ⟨(2213,2251),[24]⟩,
  ⟨(2434,2457),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R974
