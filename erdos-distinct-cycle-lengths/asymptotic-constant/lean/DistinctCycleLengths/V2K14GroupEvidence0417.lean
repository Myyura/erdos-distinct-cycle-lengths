module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R417
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 296), (299, 300), (282, 284), (315, 312), (342, 344), (339, 336), (309, 308), (313, 312), (253, 256), (326, 328), (305, 304), (276, 280)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1192),[8]⟩,
  ⟨(1201,1204),[26]⟩,
  ⟨(1244,1245),[1]⟩,
  ⟨(1246,1248),[3]⟩,
  ⟨(1456,1458),[7]⟩,
  ⟨(1471,1476),[2]⟩,
  ⟨(1486,1488),[25]⟩,
  ⟨(1508,1512),[0]⟩,
  ⟨(1532,1535),[18]⟩,
  ⟨(1555,1556),[6]⟩,
  ⟨(1556,1565),[14]⟩,
  ⟨(1608,1614),[16]⟩,
  ⟨(1747,1748),[10]⟩,
  ⟨(1795,1796),[22]⟩,
  ⟨(1881,1884),[19]⟩,
  ⟨(1892,1893),[5]⟩,
  ⟨(2054,2064),[28]⟩,
  ⟨(2091,2100),[27]⟩,
  ⟨(2105,2108),[9]⟩,
  ⟨(2121,2124),[23]⟩,
  ⟨(2136,2140),[11]⟩,
  ⟨(2182,2184),[20]⟩,
  ⟨(2188,2189),[12]⟩,
  ⟨(2190,2192),[4]⟩,
  ⟨(2395,2396),[13]⟩,
  ⟨(2432,2438),[17]⟩,
  ⟨(2440,2442),[21, 24]⟩,
  ⟨(2475,2476),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R417
