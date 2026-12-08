module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1660
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(137, 148), (357, 338), (384, 358), (326, 354), (314, 337), (267, 281), (297, 285), (283, 276), (272, 275), (283, 277), (268, 259), (273, 284)]
def word : Nat → Nat := fun i => (masks0_63[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(923,967),[14]⟩,
  ⟨(955,1009),[1]⟩,
  ⟨(1105,1109),[2]⟩,
  ⟨(1111,1112),[24]⟩,
  ⟨(1359,1396),[7]⟩,
  ⟨(1405,1415),[3]⟩,
  ⟨(1468,1527),[12]⟩,
  ⟨(1546,1578),[0]⟩,
  ⟨(1630,1655),[19]⟩,
  ⟨(1631,1665),[4]⟩,
  ⟨(1644,1656),[5]⟩,
  ⟨(1653,1670),[25]⟩,
  ⟨(1654,1675),[9]⟩,
  ⟨(1689,1704),[8]⟩,
  ⟨(1698,1710),[15]⟩,
  ⟨(1925,1934),[21]⟩,
  ⟨(1926,1944),[6]⟩,
  ⟨(1926,1958),[16]⟩,
  ⟨(1930,1943),[10]⟩,
  ⟨(1937,1951),[17]⟩,
  ⟨(1960,1963),[20]⟩,
  ⟨(2027,2068),[13]⟩,
  ⟨(2090,2143),[23]⟩,
  ⟨(2201,2202),[22]⟩,
  ⟨(2221,2237),[18]⟩,
  ⟨(2500,2505),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1660
