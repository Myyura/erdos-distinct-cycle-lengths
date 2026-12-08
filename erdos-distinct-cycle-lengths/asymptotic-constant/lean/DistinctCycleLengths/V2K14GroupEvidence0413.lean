module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R413
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 274), (320, 320), (267, 265), (299, 297), (310, 311), (354, 350), (302, 303), (307, 305), (290, 294), (305, 304), (330, 334), (326, 327)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1206),[26]⟩,
  ⟨(1225,1229),[8]⟩,
  ⟨(1238,1239),[1]⟩,
  ⟨(1239,1246),[3]⟩,
  ⟨(1433,1436),[7]⟩,
  ⟨(1445,1456),[18]⟩,
  ⟨(1480,1483),[0]⟩,
  ⟨(1545,1549),[2]⟩,
  ⟨(1546,1558),[14]⟩,
  ⟨(1597,1600),[16]⟩,
  ⟨(1607,1610),[25]⟩,
  ⟨(1617,1618),[6]⟩,
  ⟨(1837,1840),[22]⟩,
  ⟨(1838,1844),[5]⟩,
  ⟨(1843,1846),[10]⟩,
  ⟨(1847,1849),[19]⟩,
  ⟨(2080,2083),[27]⟩,
  ⟨(2118,2124),[9]⟩,
  ⟨(2136,2138),[20]⟩,
  ⟨(2142,2148),[11]⟩,
  ⟨(2145,2149),[28]⟩,
  ⟨(2181,2185),[23]⟩,
  ⟨(2189,2195),[4]⟩,
  ⟨(2190,2193),[12]⟩,
  ⟨(2436,2438),[24]⟩,
  ⟨(2445,2449),[13]⟩,
  ⟨(2455,2463),[17]⟩,
  ⟨(2464,2467),[21]⟩,
  ⟨(2478,2485),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R413
