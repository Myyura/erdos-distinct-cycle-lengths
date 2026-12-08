module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1667
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 294), (255, 245), (350, 353), (297, 289), (337, 330), (346, 341), (332, 330), (325, 334), (249, 248), (286, 292), (304, 298), (322, 323)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1167,1172),[1]⟩,
  ⟨(1190,1205),[8]⟩,
  ⟨(1192,1204),[26]⟩,
  ⟨(1231,1237),[3]⟩,
  ⟨(1499,1503),[14]⟩,
  ⟨(1504,1514),[7]⟩,
  ⟨(1534,1562),[18]⟩,
  ⟨(1544,1546),[25]⟩,
  ⟨(1549,1563),[2]⟩,
  ⟨(1584,1590),[6]⟩,
  ⟨(1592,1609),[16]⟩,
  ⟨(1617,1630),[0]⟩,
  ⟨(1697,1703),[10]⟩,
  ⟨(1851,1857),[22]⟩,
  ⟨(1898,1899),[19]⟩,
  ⟨(1899,1908),[5]⟩,
  ⟨(2039,2041),[11]⟩,
  ⟨(2091,2093),[28]⟩,
  ⟨(2093,2124),[9]⟩,
  ⟨(2110,2115),[23]⟩,
  ⟨(2128,2151),[12]⟩,
  ⟨(2141,2154),[20]⟩,
  ⟨(2145,2174),[27]⟩,
  ⟨(2154,2155),[4]⟩,
  ⟨(2397,2405),[21]⟩,
  ⟨(2430,2438),[13]⟩,
  ⟨(2519,2528),[24]⟩,
  ⟨(2545,2564),[15]⟩,
  ⟨(2552,2562),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1667
