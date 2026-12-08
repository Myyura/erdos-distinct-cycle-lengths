module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R400
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(332, 335), (268, 269), (337, 336), (317, 320), (284, 286), (347, 349), (338, 338), (322, 322), (269, 271), (252, 252), (312, 309), (305, 303)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1175,1180),[8]⟩,
  ⟨(1181,1183),[26]⟩,
  ⟨(1196,1199),[1]⟩,
  ⟨(1204,1206),[3]⟩,
  ⟨(1551,1554),[6]⟩,
  ⟨(1554,1555),[25]⟩,
  ⟨(1555,1560),[2]⟩,
  ⟨(1560,1565),[18]⟩,
  ⟨(1582,1586),[16]⟩,
  ⟨(1586,1595),[14]⟩,
  ⟨(1593,1600),[7]⟩,
  ⟨(1596,1598),[0]⟩,
  ⟨(1803,1807),[10]⟩,
  ⟨(1818,1821),[19]⟩,
  ⟨(1864,1867),[5]⟩,
  ⟨(1881,1885),[22]⟩,
  ⟨(2062,2065),[28]⟩,
  ⟨(2092,2094),[20]⟩,
  ⟨(2101,2105),[27]⟩,
  ⟨(2119,2125),[12]⟩,
  ⟨(2123,2134),[11]⟩,
  ⟨(2125,2129),[9]⟩,
  ⟨(2126,2132),[4]⟩,
  ⟨(2127,2135),[23]⟩,
  ⟨(2446,2448),[21]⟩,
  ⟨(2471,2475),[13]⟩,
  ⟨(2518,2523),[15]⟩,
  ⟨(2541,2546),[24]⟩,
  ⟨(2610,2612),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R400
