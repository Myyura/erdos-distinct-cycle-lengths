module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R695
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (300, 301), (294, 294), (348, 348), (270, 271), (334, 335), (278, 278), (324, 325), (302, 303), (300, 301), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1194),[8]⟩,
  ⟨(1204,1207),[26]⟩,
  ⟨(1210,1212),[1]⟩,
  ⟨(1228,1231),[3]⟩,
  ⟨(1418,1419),[0]⟩,
  ⟨(1480,1481),[2]⟩,
  ⟨(1520,1522),[6]⟩,
  ⟨(1526,1527),[7]⟩,
  ⟨(1568,1571),[25]⟩,
  ⟨(1570,1572),[18]⟩,
  ⟨(1610,1613),[14]⟩,
  ⟨(1612,1615),[16]⟩,
  ⟨(1792,1795),[19]⟩,
  ⟨(1832,1836),[22]⟩,
  ⟨(1838,1841),[5]⟩,
  ⟨(1862,1864),[10]⟩,
  ⟨(2058,2062),[4]⟩,
  ⟨(2066,2070),[27]⟩,
  ⟨(2106,2111),[23]⟩,
  ⟨(2128,2131),[9]⟩,
  ⟨(2128,2132),[28]⟩,
  ⟨(2166,2170),[11]⟩,
  ⟨(2168,2172),[12]⟩,
  ⟨(2172,2176),[20]⟩,
  ⟨(2420,2424),[15]⟩,
  ⟨(2442,2446),[24]⟩,
  ⟨(2462,2465),[21]⟩,
  ⟨(2490,2492),[17]⟩,
  ⟨(2490,2493),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R695
