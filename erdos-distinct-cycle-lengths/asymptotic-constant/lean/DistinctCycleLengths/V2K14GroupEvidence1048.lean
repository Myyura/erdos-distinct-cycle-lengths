module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1048
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 309), (298, 304), (252, 248), (306, 312), (300, 278), (378, 376), (300, 292), (327, 315), (288, 296), (300, 304), (317, 332), (319, 312)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1213),[8]⟩,
  ⟨(1207,1215),[26]⟩,
  ⟨(1214,1223),[1]⟩,
  ⟨(1228,1232),[3]⟩,
  ⟨(1439,1470),[0]⟩,
  ⟨(1445,1457),[7]⟩,
  ⟨(1484,1488),[18]⟩,
  ⟨(1486,1488),[2]⟩,
  ⟨(1608,1616),[14]⟩,
  ⟨(1613,1628),[16]⟩,
  ⟨(1614,1616),[6]⟩,
  ⟨(1629,1631),[25]⟩,
  ⟨(1813,1852),[19]⟩,
  ⟨(1827,1865),[10]⟩,
  ⟨(1831,1843),[22]⟩,
  ⟨(1846,1847),[5]⟩,
  ⟨(2061,2062),[9]⟩,
  ⟨(2062,2085),[27]⟩,
  ⟨(2093,2100),[20]⟩,
  ⟨(2101,2111),[28]⟩,
  ⟨(2169,2193),[11]⟩,
  ⟨(2175,2194),[4]⟩,
  ⟨(2189,2190),[12]⟩,
  ⟨(2190,2209),[23]⟩,
  ⟨(2437,2480),[15]⟩,
  ⟨(2446,2461),[24]⟩,
  ⟨(2459,2489),[13]⟩,
  ⟨(2466,2480),[21]⟩,
  ⟨(2496,2498),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1048
