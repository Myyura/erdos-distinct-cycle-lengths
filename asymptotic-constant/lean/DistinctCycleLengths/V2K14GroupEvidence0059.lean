module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R59
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 141), (156, 155), (120, 120), (172, 175), (132, 136), (162, 166), (148, 148), (164, 162), (124, 125), (148, 152), (180, 176), (176, 174)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1174),[26]⟩,
  ⟨(1172,1186),[3]⟩,
  ⟨(1208,1220),[8]⟩,
  ⟨(1216,1220),[1]⟩,
  ⟨(1412,1418),[7]⟩,
  ⟨(1436,1438),[0]⟩,
  ⟨(1492,1500),[18]⟩,
  ⟨(1546,1560),[2]⟩,
  ⟨(1592,1598),[14]⟩,
  ⟨(1606,1612),[25]⟩,
  ⟨(1620,1630),[16]⟩,
  ⟨(1628,1632),[6]⟩,
  ⟨(1748,1752),[22]⟩,
  ⟨(1768,1782),[5]⟩,
  ⟨(1880,1894),[19]⟩,
  ⟨(1892,1900),[10]⟩,
  ⟨(2012,2020),[27]⟩,
  ⟨(2064,2070),[9]⟩,
  ⟨(2104,2124),[11]⟩,
  ⟨(2112,2118),[23]⟩,
  ⟨(2128,2136),[28]⟩,
  ⟨(2128,2144),[4]⟩,
  ⟨(2132,2156),[12]⟩,
  ⟨(2144,2152),[20]⟩,
  ⟨(2344,2348),[24]⟩,
  ⟨(2448,2458),[13]⟩,
  ⟨(2460,2472),[15]⟩,
  ⟨(2524,2528),[17]⟩,
  ⟨(2566,2572),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R59
