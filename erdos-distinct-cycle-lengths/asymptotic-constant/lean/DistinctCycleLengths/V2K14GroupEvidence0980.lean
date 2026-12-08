module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R980
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (308, 294), (294, 288), (348, 346), (267, 276), (336, 344), (278, 276), (326, 332), (326, 313), (292, 298), (336, 336), (286, 286)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1210,1215),[1]⟩,
  ⟨(1219,1222),[26]⟩,
  ⟨(1221,1227),[8]⟩,
  ⟨(1224,1230),[3]⟩,
  ⟨(1429,1430),[0]⟩,
  ⟨(1480,1502),[2]⟩,
  ⟨(1527,1550),[7]⟩,
  ⟨(1528,1540),[6]⟩,
  ⟨(1564,1568),[18]⟩,
  ⟨(1610,1611),[25]⟩,
  ⟨(1613,1634),[16]⟩,
  ⟨(1620,1622),[14]⟩,
  ⟨(1797,1814),[19]⟩,
  ⟨(1829,1846),[5]⟩,
  ⟨(1847,1868),[22]⟩,
  ⟨(1879,1908),[10]⟩,
  ⟨(2071,2078),[4]⟩,
  ⟨(2095,2097),[27]⟩,
  ⟨(2129,2157),[9]⟩,
  ⟨(2147,2168),[28]⟩,
  ⟨(2149,2153),[23]⟩,
  ⟨(2170,2171),[20]⟩,
  ⟨(2175,2192),[11]⟩,
  ⟨(2183,2189),[12]⟩,
  ⟨(2442,2443),[15]⟩,
  ⟨(2467,2469),[24]⟩,
  ⟨(2472,2478),[21]⟩,
  ⟨(2508,2512),[17]⟩,
  ⟨(2515,2522),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R980
