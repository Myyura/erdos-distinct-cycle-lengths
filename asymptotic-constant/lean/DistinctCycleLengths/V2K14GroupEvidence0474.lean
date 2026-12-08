module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R474
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 318), (272, 272), (254, 250), (340, 337), (272, 272), (353, 352), (283, 281), (342, 343), (301, 303), (274, 278), (322, 326), (302, 298)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1152,1153),[3]⟩,
  ⟨(1180,1188),[1]⟩,
  ⟨(1200,1205),[26]⟩,
  ⟨(1210,1215),[8]⟩,
  ⟨(1419,1425),[0]⟩,
  ⟨(1427,1433),[2]⟩,
  ⟨(1489,1492),[7]⟩,
  ⟨(1524,1526),[18]⟩,
  ⟨(1534,1535),[6]⟩,
  ⟨(1620,1622),[25]⟩,
  ⟨(1621,1622),[14]⟩,
  ⟨(1629,1630),[16]⟩,
  ⟨(1789,1796),[5]⟩,
  ⟨(1801,1805),[22]⟩,
  ⟨(1809,1813),[19]⟩,
  ⟨(1851,1854),[10]⟩,
  ⟨(2041,2044),[9]⟩,
  ⟨(2059,2062),[27]⟩,
  ⟨(2067,2070),[28]⟩,
  ⟨(2070,2071),[4]⟩,
  ⟨(2076,2078),[20]⟩,
  ⟨(2137,2141),[11]⟩,
  ⟨(2145,2149),[12]⟩,
  ⟨(2156,2158),[23]⟩,
  ⟨(2405,2418),[15]⟩,
  ⟨(2441,2445),[24]⟩,
  ⟨(2449,2453),[21]⟩,
  ⟨(2460,2462),[13]⟩,
  ⟨(2505,2510),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R474
