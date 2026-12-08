module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1442
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 282), (296, 295), (281, 286), (260, 270), (321, 321), (324, 324), (310, 315), (306, 306), (310, 313), (300, 302), (326, 330), (343, 344)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1201,1207),[3]⟩,
  ⟨(1223,1228),[1]⟩,
  ⟨(1226,1236),[26]⟩,
  ⟨(1234,1248),[8]⟩,
  ⟨(1427,1446),[18]⟩,
  ⟨(1441,1466),[7]⟩,
  ⟨(1466,1477),[14]⟩,
  ⟨(1535,1548),[0]⟩,
  ⟨(1537,1551),[16]⟩,
  ⟨(1556,1570),[2]⟩,
  ⟨(1603,1615),[6]⟩,
  ⟨(1609,1617),[25]⟩,
  ⟨(1815,1834),[10]⟩,
  ⟨(1827,1839),[22]⟩,
  ⟨(1832,1845),[5]⟩,
  ⟨(1840,1858),[19]⟩,
  ⟨(2080,2101),[11]⟩,
  ⟨(2090,2110),[20]⟩,
  ⟨(2104,2130),[9]⟩,
  ⟨(2141,2154),[27]⟩,
  ⟨(2151,2175),[12]⟩,
  ⟨(2162,2176),[28]⟩,
  ⟨(2174,2183),[4]⟩,
  ⟨(2180,2185),[23]⟩,
  ⟨(2421,2444),[21]⟩,
  ⟨(2424,2451),[13]⟩,
  ⟨(2430,2457),[17]⟩,
  ⟨(2441,2461),[15]⟩,
  ⟨(2458,2477),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1442
