module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R530
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 326), (261, 262), (354, 356), (313, 310), (298, 300), (265, 262), (315, 314), (251, 250), (303, 306), (338, 340), (287, 286), (320, 324)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1175),[1]⟩,
  ⟨(1207,1210),[26]⟩,
  ⟨(1218,1220),[3]⟩,
  ⟨(1234,1240),[8]⟩,
  ⟨(1408,1414),[16]⟩,
  ⟨(1410,1419),[14]⟩,
  ⟨(1426,1428),[25]⟩,
  ⟨(1525,1526),[6]⟩,
  ⟨(1537,1542),[2]⟩,
  ⟨(1582,1585),[18]⟩,
  ⟨(1612,1614),[7]⟩,
  ⟨(1616,1620),[0]⟩,
  ⟨(1749,1750),[22]⟩,
  ⟨(1813,1814),[10]⟩,
  ⟨(1835,1838),[19]⟩,
  ⟨(1870,1871),[5]⟩,
  ⟨(2027,2030),[23]⟩,
  ⟨(2102,2104),[20]⟩,
  ⟨(2114,2124),[28]⟩,
  ⟨(2118,2119),[12]⟩,
  ⟨(2120,2124),[11]⟩,
  ⟨(2126,2128),[4]⟩,
  ⟨(2131,2134),[9]⟩,
  ⟨(2193,2202),[27]⟩,
  ⟨(2377,2378),[15]⟩,
  ⟨(2400,2402),[24]⟩,
  ⟨(2412,2414),[21]⟩,
  ⟨(2428,2434),[17]⟩,
  ⟨(2509,2510),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R530
