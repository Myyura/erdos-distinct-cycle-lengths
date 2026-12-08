module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1153
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(256, 236), (296, 294), (268, 288), (300, 296), (310, 312), (356, 348), (306, 304), (284, 287), (312, 308), (326, 328), (330, 348), (297, 304)]
def word : Nat → Nat := fun i => (masks0_71[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1190,1192),[1]⟩,
  ⟨(1199,1203),[23]⟩,
  ⟨(1217,1234),[0]⟩,
  ⟨(1220,1223),[19]⟩,
  ⟨(1411,1414),[15]⟩,
  ⟨(1432,1433),[8]⟩,
  ⟨(1466,1468),[3]⟩,
  ⟨(1482,1520),[7]⟩,
  ⟨(1526,1562),[5]⟩,
  ⟨(1608,1612),[9]⟩,
  ⟨(1608,1619),[27]⟩,
  ⟨(1615,1632),[6]⟩,
  ⟨(1789,1792),[20]⟩,
  ⟨(1817,1836),[2]⟩,
  ⟨(1822,1829),[22]⟩,
  ⟨(1851,1852),[12]⟩,
  ⟨(2053,2063),[26]⟩,
  ⟨(2069,2095),[16]⟩,
  ⟨(2094,2129),[17]⟩,
  ⟨(2113,2140),[25]⟩,
  ⟨(2113,2150),[10]⟩,
  ⟨(2113,2157),[28]⟩,
  ⟨(2126,2147),[4]⟩,
  ⟨(2183,2199),[18]⟩,
  ⟨(2417,2435),[21]⟩,
  ⟨(2418,2423),[14]⟩,
  ⟨(2422,2431),[24]⟩,
  ⟨(2454,2456),[13]⟩,
  ⟨(2474,2478),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1153
