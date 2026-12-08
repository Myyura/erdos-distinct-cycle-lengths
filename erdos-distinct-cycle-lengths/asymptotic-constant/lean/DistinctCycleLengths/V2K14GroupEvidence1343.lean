module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1343
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(336, 326), (296, 310), (324, 326), (268, 270), (268, 270), (324, 326), (336, 338), (276, 266), (348, 350), (277, 262), (332, 334), (324, 326)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1208,1216),[8]⟩,
  ⟨(1216,1237),[26]⟩,
  ⟨(1221,1224),[3]⟩,
  ⟨(1232,1240),[1]⟩,
  ⟨(1450,1481),[18]⟩,
  ⟨(1466,1468),[16]⟩,
  ⟨(1498,1500),[14]⟩,
  ⟨(1586,1588),[0]⟩,
  ⟨(1586,1593),[6]⟩,
  ⟨(1602,1604),[25]⟩,
  ⟨(1610,1612),[7]⟩,
  ⟨(1612,1634),[2]⟩,
  ⟨(1732,1749),[19]⟩,
  ⟨(1844,1861),[5]⟩,
  ⟨(1904,1916),[10, 22]⟩,
  ⟨(2038,2041),[20]⟩,
  ⟨(2126,2153),[27]⟩,
  ⟨(2150,2153),[12]⟩,
  ⟨(2158,2161),[4]⟩,
  ⟨(2172,2174),[23]⟩,
  ⟨(2172,2198),[9]⟩,
  ⟨(2174,2177),[28]⟩,
  ⟨(2182,2185),[11]⟩,
  ⟨(2416,2432),[15]⟩,
  ⟨(2432,2445),[21]⟩,
  ⟨(2512,2520),[17]⟩,
  ⟨(2520,2533),[13]⟩,
  ⟨(2536,2544),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1343
