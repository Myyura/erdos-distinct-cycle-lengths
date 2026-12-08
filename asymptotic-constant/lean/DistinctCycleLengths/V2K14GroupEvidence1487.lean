module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1487
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 262), (333, 329), (295, 282), (276, 274), (158, 168), (270, 283), (268, 278), (328, 332), (324, 345), (342, 348), (268, 275), (286, 278)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(912,923),[14]⟩,
  ⟨(934,968),[13]⟩,
  ⟨(1092,1114),[2]⟩,
  ⟨(1096,1108),[0]⟩,
  ⟨(1372,1400),[17]⟩,
  ⟨(1380,1407),[7]⟩,
  ⟨(1490,1532),[12]⟩,
  ⟨(1495,1518),[15]⟩,
  ⟨(1622,1672),[23]⟩,
  ⟨(1626,1672),[21]⟩,
  ⟨(1628,1654),[1]⟩,
  ⟨(1628,1659),[3]⟩,
  ⟨(1642,1680),[22]⟩,
  ⟨(1666,1685),[5]⟩,
  ⟨(1682,1683),[4]⟩,
  ⟨(1878,1931),[9]⟩,
  ⟨(1898,1939),[8]⟩,
  ⟨(1912,1950),[19]⟩,
  ⟨(1928,1948),[18]⟩,
  ⟨(1928,1958),[20]⟩,
  ⟨(1932,1955),[10]⟩,
  ⟨(2026,2072),[11]⟩,
  ⟨(2038,2053),[16]⟩,
  ⟨(2178,2220),[24]⟩,
  ⟨(2184,2217),[6]⟩,
  ⟨(2436,2471),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1487
