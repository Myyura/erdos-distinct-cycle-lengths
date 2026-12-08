module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R451
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 276), (327, 329), (286, 288), (279, 276), (293, 292), (339, 341), (338, 341), (332, 333), (279, 280), (265, 268), (306, 308), (352, 353)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1201,1203),[8]⟩,
  ⟨(1205,1206),[1]⟩,
  ⟨(1214,1222),[26]⟩,
  ⟨(1217,1226),[3]⟩,
  ⟨(1441,1442),[18]⟩,
  ⟨(1461,1462),[7]⟩,
  ⟨(1549,1550),[0, 16]⟩,
  ⟨(1555,1557),[14]⟩,
  ⟨(1600,1611),[6]⟩,
  ⟨(1608,1615),[25]⟩,
  ⟨(1609,1619),[2]⟩,
  ⟨(1769,1773),[5]⟩,
  ⟨(1822,1823),[10]⟩,
  ⟨(1859,1863),[19]⟩,
  ⟨(1901,1912),[22]⟩,
  ⟨(2087,2090),[27]⟩,
  ⟨(2088,2094),[20]⟩,
  ⟨(2099,2106),[12]⟩,
  ⟨(2107,2111),[11]⟩,
  ⟨(2108,2114),[9]⟩,
  ⟨(2147,2159),[28]⟩,
  ⟨(2194,2200),[4]⟩,
  ⟨(2202,2204),[23]⟩,
  ⟨(2386,2390),[13]⟩,
  ⟨(2453,2459),[24]⟩,
  ⟨(2479,2484),[21]⟩,
  ⟨(2512,2516),[17]⟩,
  ⟨(2546,2553),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R451
