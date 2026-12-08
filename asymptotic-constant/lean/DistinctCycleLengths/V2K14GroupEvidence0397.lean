module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R397
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 314), (311, 310), (344, 344), (298, 300), (253, 250), (307, 310), (322, 324), (339, 342), (298, 300), (312, 312), (256, 256), (278, 276)]
def word : Nat → Nat := fun i => (masks0_77[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1180),[1]⟩,
  ⟨(1184,1188),[0]⟩,
  ⟨(1214,1220),[21]⟩,
  ⟨(1237,1242),[23]⟩,
  ⟨(1412,1416),[9]⟩,
  ⟨(1462,1463),[4]⟩,
  ⟨(1482,1484),[7]⟩,
  ⟨(1500,1504),[25]⟩,
  ⟨(1538,1540),[8]⟩,
  ⟨(1545,1546),[5]⟩,
  ⟨(1589,1594),[3]⟩,
  ⟨(1623,1630),[15]⟩,
  ⟨(1736,1740),[2]⟩,
  ⟨(1773,1778),[14]⟩,
  ⟨(1869,1874),[22]⟩,
  ⟨(1880,1888),[19]⟩,
  ⟨(2042,2045),[6]⟩,
  ⟨(2053,2058),[18]⟩,
  ⟨(2082,2084),[27]⟩,
  ⟨(2094,2100),[10]⟩,
  ⟨(2123,2126),[16]⟩,
  ⟨(2138,2140),[28]⟩,
  ⟨(2179,2190),[17]⟩,
  ⟨(2182,2188),[26]⟩,
  ⟨(2405,2410),[13]⟩,
  ⟨(2421,2426),[24]⟩,
  ⟨(2439,2446),[12]⟩,
  ⟨(2442,2444),[20]⟩,
  ⟨(2445,2450),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R397
