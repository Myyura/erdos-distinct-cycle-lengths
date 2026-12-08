module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1171
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 263), (340, 322), (291, 288), (270, 280), (171, 161), (270, 285), (272, 274), (354, 308), (309, 363), (331, 356), (276, 268), (295, 275)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(893,945),[14]⟩,
  ⟨(916,987),[13]⟩,
  ⟨(1102,1113),[2]⟩,
  ⟨(1106,1107),[0]⟩,
  ⟨(1379,1398),[17]⟩,
  ⟨(1381,1419),[7]⟩,
  ⟨(1473,1550),[15]⟩,
  ⟨(1477,1553),[12]⟩,
  ⟨(1630,1658),[1]⟩,
  ⟨(1635,1656),[3]⟩,
  ⟨(1646,1668),[21]⟩,
  ⟨(1652,1654),[23]⟩,
  ⟨(1669,1672),[22]⟩,
  ⟨(1676,1700),[4]⟩,
  ⟨(1679,1680),[5]⟩,
  ⟨(1889,1931),[9]⟩,
  ⟨(1906,1949),[8]⟩,
  ⟨(1925,1965),[18]⟩,
  ⟨(1929,1944),[19]⟩,
  ⟨(1933,1967),[20]⟩,
  ⟨(1951,1954),[10]⟩,
  ⟨(1994,2109),[11]⟩,
  ⟨(2025,2073),[16]⟩,
  ⟨(2200,2219),[24]⟩,
  ⟨(2204,2210),[6]⟩,
  ⟨(2437,2476),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1171
