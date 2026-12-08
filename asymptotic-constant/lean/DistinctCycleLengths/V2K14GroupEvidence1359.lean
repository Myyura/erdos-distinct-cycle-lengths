module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1359
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 313), (314, 318), (377, 379), (278, 274), (309, 312), (255, 253), (323, 322), (274, 271), (290, 286), (289, 292), (299, 298), (306, 303)]
def word : Nat → Nat := fun i => (masks0_55[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1175,1183),[8]⟩,
  ⟨(1176,1178),[14]⟩,
  ⟨(1215,1217),[6]⟩,
  ⟨(1235,1242),[3]⟩,
  ⟨(1408,1415),[16]⟩,
  ⟨(1411,1424),[24]⟩,
  ⟨(1424,1431),[25]⟩,
  ⟨(1489,1494),[1]⟩,
  ⟨(1574,1580),[7]⟩,
  ⟨(1576,1578),[21]⟩,
  ⟨(1586,1594),[5]⟩,
  ⟨(1627,1629),[0]⟩,
  ⟨(1782,1785),[18]⟩,
  ⟨(1784,1788),[12]⟩,
  ⟨(1803,1805),[22]⟩,
  ⟨(1873,1874),[2]⟩,
  ⟨(2027,2034),[19]⟩,
  ⟨(2045,2054),[10]⟩,
  ⟨(2058,2061),[11]⟩,
  ⟨(2108,2113),[4]⟩,
  ⟨(2140,2144),[20]⟩,
  ⟨(2145,2151),[13]⟩,
  ⟨(2147,2149),[28]⟩,
  ⟨(2179,2181),[15]⟩,
  ⟨(2409,2412),[26]⟩,
  ⟨(2410,2412),[27]⟩,
  ⟨(2413,2424),[17]⟩,
  ⟨(2434,2439),[23]⟩,
  ⟨(2442,2445),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1359
