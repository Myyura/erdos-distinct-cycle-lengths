module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1633
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(135, 138), (327, 326), (337, 339), (360, 365), (345, 346), (289, 289), (297, 297), (274, 274), (279, 283), (277, 276), (253, 248), (282, 283)]
def word : Nat → Nat := fun i => (masks0_64[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(913,917),[1]⟩,
  ⟨(979,985),[14]⟩,
  ⟨(1112,1116),[24]⟩,
  ⟨(1117,1121),[2]⟩,
  ⟨(1390,1401),[7]⟩,
  ⟨(1391,1396),[3]⟩,
  ⟨(1532,1534),[0]⟩,
  ⟨(1543,1553),[12]⟩,
  ⟨(1631,1634),[5]⟩,
  ⟨(1649,1656),[19]⟩,
  ⟨(1653,1662),[9]⟩,
  ⟨(1655,1658),[4]⟩,
  ⟨(1667,1669),[25]⟩,
  ⟨(1680,1689),[15]⟩,
  ⟨(1690,1705),[8]⟩,
  ⟨(1912,1917),[21]⟩,
  ⟨(1918,1919),[6]⟩,
  ⟨(1923,1924),[17]⟩,
  ⟨(1933,1940),[10]⟩,
  ⟨(1944,1951),[16]⟩,
  ⟨(1949,1960),[20]⟩,
  ⟨(2080,2084),[23]⟩,
  ⟨(2100,2104),[13]⟩,
  ⟨(2192,2195),[22]⟩,
  ⟨(2207,2212),[18]⟩,
  ⟨(2511,2521),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1633
