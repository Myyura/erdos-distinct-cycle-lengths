module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1451
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 296), (271, 270), (314, 311), (288, 287), (306, 304), (307, 307), (356, 352), (264, 263), (298, 298), (290, 289), (331, 331), (350, 350)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1177,1182),[3]⟩,
  ⟨(1201,1205),[1]⟩,
  ⟨(1202,1208),[26]⟩,
  ⟨(1239,1242),[8]⟩,
  ⟨(1423,1427),[14]⟩,
  ⟨(1446,1453),[18]⟩,
  ⟨(1492,1496),[16]⟩,
  ⟨(1544,1553),[7]⟩,
  ⟨(1549,1550),[25]⟩,
  ⟨(1613,1623),[0]⟩,
  ⟨(1614,1622),[2]⟩,
  ⟨(1629,1634),[6]⟩,
  ⟨(1801,1810),[22]⟩,
  ⟨(1832,1835),[10]⟩,
  ⟨(1838,1845),[5]⟩,
  ⟨(1845,1854),[19]⟩,
  ⟨(2055,2064),[20]⟩,
  ⟨(2088,2093),[23]⟩,
  ⟨(2099,2107),[11]⟩,
  ⟨(2111,2119),[27]⟩,
  ⟨(2112,2118),[28]⟩,
  ⟨(2153,2164),[9]⟩,
  ⟨(2168,2176),[12]⟩,
  ⟨(2168,2177),[4]⟩,
  ⟨(2438,2447),[21]⟩,
  ⟨(2444,2456),[15]⟩,
  ⟨(2462,2473),[24]⟩,
  ⟨(2469,2475),[13]⟩,
  ⟨(2497,2507),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1451
