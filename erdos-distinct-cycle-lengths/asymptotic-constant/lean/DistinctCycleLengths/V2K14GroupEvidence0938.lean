module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R938
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 280), (322, 326), (356, 353), (270, 266), (281, 280), (312, 312), (324, 324), (315, 313), (309, 308), (264, 264), (313, 312), (309, 311)]
def word : Nat → Nat := fun i => (masks0_67[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1197,1198),[1]⟩,
  ⟨(1198,1199),[6]⟩,
  ⟨(1207,1216),[7]⟩,
  ⟨(1209,1212),[26]⟩,
  ⟨(1434,1439),[19]⟩,
  ⟨(1483,1491),[16]⟩,
  ⟨(1489,1493),[8]⟩,
  ⟨(1497,1500),[14]⟩,
  ⟨(1548,1551),[0]⟩,
  ⟨(1578,1579),[3]⟩,
  ⟨(1612,1614),[22]⟩,
  ⟨(1624,1626),[2]⟩,
  ⟨(1769,1773),[4]⟩,
  ⟨(1800,1810),[18]⟩,
  ⟨(1845,1851),[9]⟩,
  ⟨(1880,1882),[25]⟩,
  ⟨(2066,2073),[13]⟩,
  ⟨(2072,2074),[21]⟩,
  ⟨(2080,2082),[11]⟩,
  ⟨(2109,2115),[27]⟩,
  ⟨(2125,2131),[5]⟩,
  ⟨(2127,2128),[10]⟩,
  ⟨(2158,2167),[24]⟩,
  ⟨(2187,2188),[28]⟩,
  ⟨(2420,2423),[12]⟩,
  ⟨(2438,2445),[20]⟩,
  ⟨(2453,2454),[23]⟩,
  ⟨(2471,2480),[17]⟩,
  ⟨(2485,2489),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R938
