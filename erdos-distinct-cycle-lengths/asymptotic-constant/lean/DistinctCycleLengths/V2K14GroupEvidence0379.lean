module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R379
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(338, 341), (293, 297), (327, 329), (291, 291), (264, 266), (306, 309), (319, 321), (297, 293), (320, 319), (254, 252), (317, 318), (331, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1187),[3]⟩,
  ⟨(1185,1190),[26]⟩,
  ⟨(1204,1206),[8]⟩,
  ⟨(1212,1222),[1]⟩,
  ⟨(1475,1477),[16]⟩,
  ⟨(1506,1507),[18]⟩,
  ⟨(1525,1531),[14]⟩,
  ⟨(1527,1528),[6]⟩,
  ⟨(1567,1571),[25]⟩,
  ⟨(1579,1585),[0]⟩,
  ⟨(1587,1593),[2]⟩,
  ⟨(1595,1601),[7]⟩,
  ⟨(1751,1756),[19]⟩,
  ⟨(1806,1815),[5]⟩,
  ⟨(1862,1868),[22]⟩,
  ⟨(1890,1894),[10]⟩,
  ⟨(2043,2046),[20]⟩,
  ⟨(2071,2076),[12]⟩,
  ⟨(2105,2114),[4]⟩,
  ⟨(2121,2130),[11]⟩,
  ⟨(2128,2131),[27]⟩,
  ⟨(2131,2141),[9]⟩,
  ⟨(2136,2139),[28]⟩,
  ⟨(2149,2153),[23]⟩,
  ⟨(2428,2434),[15]⟩,
  ⟨(2440,2441),[21]⟩,
  ⟨(2484,2487),[13]⟩,
  ⟨(2488,2496),[24]⟩,
  ⟨(2526,2530),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R379
