module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1533
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 289), (274, 276), (278, 279), (278, 282), (283, 284), (278, 281), (286, 286), (293, 294), (292, 294), (289, 289), (276, 278), (307, 308)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1119,1125),[3]⟩,
  ⟨(1123,1130),[1]⟩,
  ⟨(1134,1141),[14]⟩,
  ⟨(1149,1155),[22]⟩,
  ⟨(1157,1160),[0]⟩,
  ⟨(1164,1169),[13]⟩,
  ⟨(1692,1702),[8]⟩,
  ⟨(1697,1708),[6]⟩,
  ⟨(1700,1713),[23]⟩,
  ⟨(1701,1707),[16]⟩,
  ⟨(1705,1714),[18]⟩,
  ⟨(1705,1716),[9]⟩,
  ⟨(1707,1713),[12]⟩,
  ⟨(1712,1718),[25]⟩,
  ⟨(1712,1719),[10]⟩,
  ⟨(1713,1723),[15]⟩,
  ⟨(1714,1721),[17]⟩,
  ⟨(1714,1722),[2]⟩,
  ⟨(1720,1727),[4]⟩,
  ⟨(1728,1738),[19]⟩,
  ⟨(1729,1736),[21]⟩,
  ⟨(1735,1743),[11]⟩,
  ⟨(2263,2276),[27]⟩,
  ⟨(2272,2280),[20]⟩,
  ⟨(2276,2290),[7]⟩,
  ⟨(2277,2289),[5]⟩,
  ⟨(2291,2305),[24]⟩,
  ⟨(2313,2320),[26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1533
