module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R773
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 277), (320, 320), (267, 266), (299, 298), (310, 310), (354, 353), (302, 302), (307, 306), (290, 290), (305, 304), (330, 330), (326, 326)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1202,1204),[26]⟩,
  ⟨(1224,1225),[8]⟩,
  ⟨(1237,1238),[1]⟩,
  ⟨(1243,1246),[3]⟩,
  ⟨(1433,1436),[7]⟩,
  ⟨(1451,1456),[18]⟩,
  ⟨(1481,1483),[0]⟩,
  ⟨(1544,1545),[2]⟩,
  ⟨(1554,1558),[14]⟩,
  ⟨(1597,1600),[16]⟩,
  ⟨(1605,1607),[25]⟩,
  ⟨(1615,1617),[6]⟩,
  ⟨(1837,1840),[22]⟩,
  ⟨(1840,1844),[5]⟩,
  ⟨(1841,1843),[10]⟩,
  ⟨(1846,1849),[19]⟩,
  ⟨(2079,2083),[27]⟩,
  ⟨(2116,2118),[9]⟩,
  ⟨(2134,2138),[20]⟩,
  ⟨(2142,2145),[28]⟩,
  ⟨(2144,2148),[11]⟩,
  ⟨(2182,2185),[23]⟩,
  ⟨(2187,2190),[12]⟩,
  ⟨(2192,2195),[4]⟩,
  ⟨(2434,2438),[24]⟩,
  ⟨(2444,2449),[13]⟩,
  ⟨(2458,2463),[17]⟩,
  ⟨(2463,2467),[21]⟩,
  ⟨(2481,2485),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R773
