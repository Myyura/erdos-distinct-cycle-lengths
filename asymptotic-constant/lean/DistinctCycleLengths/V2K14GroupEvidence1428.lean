module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1428
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (296, 299), (300, 297), (352, 350), (268, 270), (328, 332), (280, 279), (320, 323), (300, 302), (296, 299), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_76[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1203),[26]⟩,
  ⟨(1204,1209),[1]⟩,
  ⟨(1236,1242),[10]⟩,
  ⟨(1250,1252),[3]⟩,
  ⟨(1422,1424),[0]⟩,
  ⟨(1468,1470),[4]⟩,
  ⟨(1483,1484),[2]⟩,
  ⟨(1504,1509),[7]⟩,
  ⟨(1512,1517),[23]⟩,
  ⟨(1540,1550),[18]⟩,
  ⟨(1600,1608),[14]⟩,
  ⟨(1604,1611),[16]⟩,
  ⟨(1768,1779),[8]⟩,
  ⟨(1832,1841),[21]⟩,
  ⟨(1848,1851),[5]⟩,
  ⟨(1855,1856),[22]⟩,
  ⟨(2060,2067),[27]⟩,
  ⟨(2116,2120),[9]⟩,
  ⟨(2120,2128),[28]⟩,
  ⟨(2136,2139),[6]⟩,
  ⟨(2152,2161),[20]⟩,
  ⟨(2156,2165),[11]⟩,
  ⟨(2160,2168),[13]⟩,
  ⟨(2180,2186),[25]⟩,
  ⟨(2364,2378),[19]⟩,
  ⟨(2412,2421),[12]⟩,
  ⟨(2416,2422),[15]⟩,
  ⟨(2452,2456),[24]⟩,
  ⟨(2492,2493),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1428
