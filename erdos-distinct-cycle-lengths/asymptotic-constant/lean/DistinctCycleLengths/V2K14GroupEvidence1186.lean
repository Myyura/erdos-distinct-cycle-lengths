module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1186
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (335, 324), (340, 346), (359, 369), (345, 345), (288, 288), (300, 300), (276, 277), (276, 289), (276, 277), (264, 241), (276, 289)]
def word : Nat → Nat := fun i => (masks0_64[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(911,939),[1]⟩,
  ⟨(980,991),[14]⟩,
  ⟨(1104,1132),[24]⟩,
  ⟨(1118,1128),[2]⟩,
  ⟨(1396,1408),[7]⟩,
  ⟨(1399,1406),[3]⟩,
  ⟨(1532,1569),[12]⟩,
  ⟨(1539,1547),[0]⟩,
  ⟨(1625,1658),[5]⟩,
  ⟨(1658,1661),[4, 19]⟩,
  ⟨(1665,1671),[9]⟩,
  ⟨(1672,1680),[25]⟩,
  ⟨(1689,1707),[15]⟩,
  ⟨(1689,1731),[8]⟩,
  ⟨(1924,1927),[6, 21]⟩,
  ⟨(1926,1948),[17]⟩,
  ⟨(1948,1950),[10]⟩,
  ⟨(1948,1962),[16]⟩,
  ⟨(1951,1984),[20]⟩,
  ⟨(2091,2101),[23]⟩,
  ⟨(2108,2109),[13]⟩,
  ⟨(2203,2210),[22]⟩,
  ⟨(2217,2225),[18]⟩,
  ⟨(2519,2538),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1186
