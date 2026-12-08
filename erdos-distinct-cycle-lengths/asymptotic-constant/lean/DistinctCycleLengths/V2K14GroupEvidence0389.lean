module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R389
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (299, 300), (297, 295), (350, 349), (270, 271), (332, 334), (279, 278), (323, 324), (302, 303), (299, 300), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1195),[8]⟩,
  ⟨(1203,1205),[26]⟩,
  ⟨(1209,1211),[1]⟩,
  ⟨(1227,1229),[3]⟩,
  ⟨(1420,1422),[0]⟩,
  ⟨(1481,1483),[2]⟩,
  ⟨(1518,1520),[6]⟩,
  ⟨(1529,1532),[7]⟩,
  ⟨(1565,1569),[25]⟩,
  ⟨(1572,1573),[18]⟩,
  ⟨(1608,1611),[14]⟩,
  ⟨(1611,1614),[16]⟩,
  ⟨(1793,1794),[19]⟩,
  ⟨(1832,1834),[22]⟩,
  ⟨(1838,1840),[5]⟩,
  ⟨(1863,1864),[10]⟩,
  ⟨(2055,2059),[4]⟩,
  ⟨(2067,2069),[27]⟩,
  ⟨(2102,2108),[23]⟩,
  ⟨(2128,2130),[28]⟩,
  ⟨(2132,2133),[9]⟩,
  ⟨(2165,2168),[11]⟩,
  ⟨(2168,2171),[12]⟩,
  ⟨(2174,2175),[20]⟩,
  ⟨(2422,2423),[15]⟩,
  ⟨(2443,2445),[24]⟩,
  ⟨(2462,2463),[21]⟩,
  ⟨(2492,2493),[13, 17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R389
