module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1561
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 282), (280, 286), (283, 282), (287, 292), (286, 288), (292, 289), (298, 304), (289, 284), (285, 289), (280, 280), (283, 285), (279, 285)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1127,1139),[13]⟩,
  ⟨(1135,1137),[3]⟩,
  ⟨(1141,1143),[6]⟩,
  ⟨(1144,1145),[14]⟩,
  ⟨(1154,1169),[1]⟩,
  ⟨(1158,1162),[15]⟩,
  ⟨(1700,1702),[5]⟩,
  ⟨(1702,1716),[9]⟩,
  ⟨(1709,1715),[2]⟩,
  ⟨(1709,1720),[18]⟩,
  ⟨(1709,1721),[19]⟩,
  ⟨(1710,1721),[22]⟩,
  ⟨(1712,1714),[10]⟩,
  ⟨(1715,1738),[11]⟩,
  ⟨(1716,1723),[17]⟩,
  ⟨(1716,1725),[4]⟩,
  ⟨(1718,1730),[23]⟩,
  ⟨(1719,1722),[25]⟩,
  ⟨(1725,1729),[16]⟩,
  ⟨(1725,1734),[8]⟩,
  ⟨(1725,1738),[0]⟩,
  ⟨(1727,1731),[27]⟩,
  ⟨(2267,2282),[21]⟩,
  ⟨(2286,2298),[26]⟩,
  ⟨(2287,2288),[24]⟩,
  ⟨(2290,2315),[7]⟩,
  ⟨(2294,2300),[20]⟩,
  ⟨(2294,2307),[12]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1561
