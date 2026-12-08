module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R437
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(291, 293), (274, 270), (323, 327), (275, 274), (307, 309), (311, 311), (337, 333), (299, 299), (299, 302), (268, 271), (339, 343), (323, 327)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1179),[3]⟩,
  ⟨(1203,1205),[26]⟩,
  ⟨(1204,1212),[8]⟩,
  ⟨(1211,1215),[1]⟩,
  ⟨(1447,1450),[14]⟩,
  ⟨(1456,1464),[18]⟩,
  ⟨(1525,1529),[7]⟩,
  ⟨(1531,1536),[16]⟩,
  ⟨(1571,1582),[25]⟩,
  ⟨(1578,1585),[6]⟩,
  ⟨(1581,1589),[0]⟩,
  ⟨(1596,1600),[2]⟩,
  ⟨(1801,1809),[10]⟩,
  ⟨(1809,1813),[19]⟩,
  ⟨(1839,1854),[5]⟩,
  ⟨(1842,1843),[22]⟩,
  ⟨(2054,2055),[11]⟩,
  ⟨(2085,2093),[20]⟩,
  ⟨(2104,2111),[23]⟩,
  ⟨(2110,2128),[27]⟩,
  ⟨(2111,2114),[4]⟩,
  ⟨(2125,2139),[28]⟩,
  ⟨(2136,2143),[12]⟩,
  ⟨(2154,2158),[9]⟩,
  ⟨(2406,2410),[21]⟩,
  ⟨(2429,2448),[13]⟩,
  ⟨(2449,2450),[15]⟩,
  ⟨(2498,2507),[17]⟩,
  ⟨(2506,2517),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R437
