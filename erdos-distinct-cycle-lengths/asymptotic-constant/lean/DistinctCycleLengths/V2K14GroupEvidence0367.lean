module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R367
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 271), (348, 349), (273, 275), (273, 275), (135, 135), (273, 275), (273, 275), (341, 343), (341, 343), (341, 343), (271, 271), (314, 308)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(953,957),[13]⟩,
  ⟨(960,963),[14]⟩,
  ⟨(1129,1131),[0, 2]⟩,
  ⟨(1363,1371),[17]⟩,
  ⟨(1370,1377),[7]⟩,
  ⟨(1542,1544),[12]⟩,
  ⟨(1549,1550),[15]⟩,
  ⟨(1634,1642),[1, 21, 23]⟩,
  ⟨(1641,1648),[3, 5]⟩,
  ⟨(1677,1679),[22]⟩,
  ⟨(1684,1685),[4]⟩,
  ⟨(1905,1913),[19]⟩,
  ⟨(1912,1919),[9]⟩,
  ⟨(1948,1950),[18, 20]⟩,
  ⟨(1955,1956),[8, 10]⟩,
  ⟨(2045,2057),[11]⟩,
  ⟨(2052,2063),[16]⟩,
  ⟨(2219,2221),[24]⟩,
  ⟨(2226,2227),[6]⟩,
  ⟨(2463,2478),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R367
