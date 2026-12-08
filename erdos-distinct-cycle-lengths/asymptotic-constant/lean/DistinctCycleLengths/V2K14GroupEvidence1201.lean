module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1201
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 314), (296, 302), (324, 318), (328, 348), (256, 236), (333, 336), (280, 278), (325, 321), (341, 340), (248, 249), (312, 312), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1164,1206),[1]⟩,
  ⟨(1188,1194),[26]⟩,
  ⟨(1196,1197),[8]⟩,
  ⟨(1201,1205),[3]⟩,
  ⟨(1418,1474),[0]⟩,
  ⟨(1445,1447),[6]⟩,
  ⟨(1482,1484),[2]⟩,
  ⟨(1550,1567),[18]⟩,
  ⟨(1553,1554),[16]⟩,
  ⟨(1581,1583),[25]⟩,
  ⟨(1598,1615),[7]⟩,
  ⟨(1621,1624),[14]⟩,
  ⟨(1704,1709),[19]⟩,
  ⟨(1765,1815),[5]⟩,
  ⟨(1888,1891),[10]⟩,
  ⟨(1895,1899),[22]⟩,
  ⟨(1987,2027),[4]⟩,
  ⟨(2050,2108),[27]⟩,
  ⟨(2086,2089),[20]⟩,
  ⟨(2098,2099),[12]⟩,
  ⟨(2114,2118),[28]⟩,
  ⟨(2121,2165),[23]⟩,
  ⟨(2134,2137),[9]⟩,
  ⟨(2167,2168),[11]⟩,
  ⟨(2396,2403),[21]⟩,
  ⟨(2411,2414),[15]⟩,
  ⟨(2455,2513),[24]⟩,
  ⟨(2489,2500),[13]⟩,
  ⟨(2499,2516),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1201
