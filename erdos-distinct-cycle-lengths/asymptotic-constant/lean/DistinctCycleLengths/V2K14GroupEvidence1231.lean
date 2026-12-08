module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1231
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(368, 355), (250, 257), (262, 245), (336, 340), (324, 328), (312, 316), (324, 328), (294, 284), (324, 328), (306, 284), (324, 352), (270, 284)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1212,1224),[0]⟩,
  ⟨(1212,1236),[26]⟩,
  ⟨(1224,1248),[6]⟩,
  ⟨(1236,1248),[15]⟩,
  ⟨(1418,1454),[2]⟩,
  ⟨(1430,1454),[3]⟩,
  ⟨(1442,1454),[22]⟩,
  ⟨(1578,1608),[1, 8]⟩,
  ⟨(1590,1620),[17]⟩,
  ⟨(1596,1614),[7]⟩,
  ⟨(1614,1632),[13]⟩,
  ⟨(1736,1738),[16]⟩,
  ⟨(1848,1892),[25]⟩,
  ⟨(1880,1896),[11]⟩,
  ⟨(1892,1908),[5]⟩,
  ⟨(2030,2034),[28]⟩,
  ⟨(2152,2154),[4]⟩,
  ⟨(2152,2202),[19]⟩,
  ⟨(2154,2164),[23]⟩,
  ⟨(2164,2166),[20]⟩,
  ⟨(2166,2176),[18]⟩,
  ⟨(2188,2190),[14, 27]⟩,
  ⟨(2382,2384),[12]⟩,
  ⟨(2418,2420),[21]⟩,
  ⟨(2456,2494),[9]⟩,
  ⟨(2508,2560),[10]⟩,
  ⟨(2532,2536),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1231
