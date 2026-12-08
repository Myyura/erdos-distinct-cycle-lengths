module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R401
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(330, 332), (267, 268), (338, 338), (315, 316), (283, 284), (346, 347), (338, 338), (322, 322), (267, 268), (252, 252), (315, 313), (307, 306)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1174),[8]⟩,
  ⟨(1179,1180),[26]⟩,
  ⟨(1195,1197),[1]⟩,
  ⟨(1203,1205),[3]⟩,
  ⟨(1556,1557),[25]⟩,
  ⟨(1556,1558),[6]⟩,
  ⟨(1557,1560),[18]⟩,
  ⟨(1563,1565),[2]⟩,
  ⟨(1580,1585),[14]⟩,
  ⟨(1581,1582),[16]⟩,
  ⟨(1588,1592),[7]⟩,
  ⟨(1596,1598),[0]⟩,
  ⟨(1801,1803),[10]⟩,
  ⟨(1817,1818),[19]⟩,
  ⟨(1864,1866),[5]⟩,
  ⟨(1878,1881),[22]⟩,
  ⟨(2067,2068),[28]⟩,
  ⟨(2092,2093),[20]⟩,
  ⟨(2099,2102),[27]⟩,
  ⟨(2115,2121),[11]⟩,
  ⟨(2116,2118),[12]⟩,
  ⟨(2122,2127),[23]⟩,
  ⟨(2123,2125),[9]⟩,
  ⟨(2123,2127),[4]⟩,
  ⟨(2446,2447),[21]⟩,
  ⟨(2470,2472),[13]⟩,
  ⟨(2516,2519),[15]⟩,
  ⟨(2539,2542),[24]⟩,
  ⟨(2611,2612),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R401
