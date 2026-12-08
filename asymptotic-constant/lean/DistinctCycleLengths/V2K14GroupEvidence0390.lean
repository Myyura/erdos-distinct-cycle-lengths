module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R390
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (297, 300), (298, 295), (351, 349), (269, 271), (330, 334), (279, 278), (321, 324), (301, 303), (297, 300), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1193,1195),[8]⟩,
  ⟨(1198,1205),[26]⟩,
  ⟨(1206,1211),[1]⟩,
  ⟨(1222,1229),[3]⟩,
  ⟨(1420,1422),[0]⟩,
  ⟨(1481,1482),[2]⟩,
  ⟨(1514,1520),[6]⟩,
  ⟨(1529,1533),[7]⟩,
  ⟨(1560,1569),[25]⟩,
  ⟨(1571,1572),[18]⟩,
  ⟨(1603,1611),[14]⟩,
  ⟨(1607,1614),[16]⟩,
  ⟨(1789,1794),[19]⟩,
  ⟨(1826,1834),[22]⟩,
  ⟨(1834,1840),[5]⟩,
  ⟨(1861,1864),[10]⟩,
  ⟨(2048,2059),[4]⟩,
  ⟨(2062,2069),[27]⟩,
  ⟨(2094,2108),[23]⟩,
  ⟨(2122,2130),[28]⟩,
  ⟨(2131,2132),[9]⟩,
  ⟨(2159,2168),[11]⟩,
  ⟨(2163,2171),[12]⟩,
  ⟨(2169,2175),[20]⟩,
  ⟨(2417,2423),[15]⟩,
  ⟨(2438,2445),[24]⟩,
  ⟨(2457,2463),[21]⟩,
  ⟨(2489,2493),[13]⟩,
  ⟨(2491,2492),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R390
