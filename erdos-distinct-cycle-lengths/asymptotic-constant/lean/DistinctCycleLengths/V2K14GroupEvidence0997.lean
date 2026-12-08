module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R997
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 275), (340, 322), (272, 276), (272, 276), (171, 161), (272, 288), (272, 276), (340, 298), (316, 358), (340, 370), (271, 263), (295, 275)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(895,951),[14]⟩,
  ⟨(927,991),[13]⟩,
  ⟨(1102,1110),[0, 2]⟩,
  ⟨(1371,1405),[7]⟩,
  ⟨(1381,1395),[17]⟩,
  ⟨(1447,1519),[15]⟩,
  ⟨(1495,1567),[12]⟩,
  ⟨(1630,1654),[1]⟩,
  ⟨(1632,1642),[23]⟩,
  ⟨(1642,1656),[21]⟩,
  ⟨(1656,1666),[22]⟩,
  ⟨(1666,1680),[3, 5]⟩,
  ⟨(1680,1690),[4]⟩,
  ⟨(1913,1931),[9]⟩,
  ⟨(1931,1937),[10, 19]⟩,
  ⟨(1931,1961),[18, 20]⟩,
  ⟨(1937,1955),[8]⟩,
  ⟨(1999,2039),[16]⟩,
  ⟨(2015,2119),[11]⟩,
  ⟨(2182,2208),[24]⟩,
  ⟨(2230,2232),[6]⟩,
  ⟨(2424,2464),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R997
