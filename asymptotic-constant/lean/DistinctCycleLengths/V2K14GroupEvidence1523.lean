module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1523
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 288), (252, 244), (350, 353), (293, 291), (335, 333), (347, 340), (335, 328), (329, 328), (251, 247), (289, 290), (303, 304), (321, 325)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1169,1170),[1]⟩,
  ⟨(1193,1204),[26]⟩,
  ⟨(1196,1200),[8]⟩,
  ⟨(1227,1238),[3]⟩,
  ⟨(1491,1501),[14]⟩,
  ⟨(1507,1509),[7]⟩,
  ⟨(1541,1550),[18]⟩,
  ⟨(1544,1551),[25]⟩,
  ⟨(1554,1561),[2]⟩,
  ⟨(1587,1595),[6]⟩,
  ⟨(1596,1607),[16]⟩,
  ⟨(1621,1627),[0]⟩,
  ⟨(1699,1700),[10]⟩,
  ⟨(1840,1864),[22]⟩,
  ⟨(1895,1902),[19]⟩,
  ⟨(1904,1908),[5]⟩,
  ⟨(2028,2047),[11]⟩,
  ⟨(2091,2095),[28]⟩,
  ⟨(2100,2119),[9]⟩,
  ⟨(2105,2115),[23]⟩,
  ⟨(2133,2153),[12]⟩,
  ⟨(2143,2151),[20]⟩,
  ⟨(2148,2159),[4]⟩,
  ⟨(2155,2164),[27]⟩,
  ⟨(2398,2402),[21]⟩,
  ⟨(2434,2438),[13]⟩,
  ⟨(2521,2530),[24]⟩,
  ⟨(2542,2562),[15]⟩,
  ⟨(2557,2558),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1523
