module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1630
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(258, 257), (335, 330), (292, 291), (276, 276), (168, 164), (275, 274), (277, 274), (339, 328), (332, 341), (344, 346), (275, 269), (290, 282)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(915,932),[14]⟩,
  ⟨(951,956),[13]⟩,
  ⟨(1099,1117),[2]⟩,
  ⟨(1106,1116),[0]⟩,
  ⟨(1388,1404),[17]⟩,
  ⟨(1400,1402),[7]⟩,
  ⟨(1507,1532),[15]⟩,
  ⟨(1517,1518),[12]⟩,
  ⟨(1641,1653),[1]⟩,
  ⟨(1647,1658),[3]⟩,
  ⟨(1652,1667),[23]⟩,
  ⟨(1655,1664),[21]⟩,
  ⟨(1665,1680),[22]⟩,
  ⟨(1674,1689),[5]⟩,
  ⟨(1687,1706),[4]⟩,
  ⟨(1911,1921),[9]⟩,
  ⟨(1924,1934),[8]⟩,
  ⟨(1929,1951),[19]⟩,
  ⟨(1939,1967),[20]⟩,
  ⟨(1942,1968),[18]⟩,
  ⟨(1951,1969),[10]⟩,
  ⟨(2042,2069),[16]⟩,
  ⟨(2054,2059),[11]⟩,
  ⟨(2198,2221),[6]⟩,
  ⟨(2206,2231),[24]⟩,
  ⟨(2460,2470),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1630
