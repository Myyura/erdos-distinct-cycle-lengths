module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R450
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(341, 337), (289, 291), (341, 343), (323, 320), (313, 312), (277, 279), (324, 327), (262, 263), (302, 303), (316, 319), (285, 287), (294, 295)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1212),[26]⟩,
  ⟨(1223,1232),[3]⟩,
  ⟨(1227,1228),[1]⟩,
  ⟨(1230,1232),[8]⟩,
  ⟨(1420,1427),[25]⟩,
  ⟨(1460,1461),[16]⟩,
  ⟨(1490,1492),[14]⟩,
  ⟨(1496,1507),[6]⟩,
  ⟨(1533,1543),[2]⟩,
  ⟨(1582,1583),[18]⟩,
  ⟨(1613,1614),[0]⟩,
  ⟨(1630,1631),[7]⟩,
  ⟨(1795,1806),[22]⟩,
  ⟨(1832,1836),[19]⟩,
  ⟨(1833,1834),[10]⟩,
  ⟨(1873,1877),[5]⟩,
  ⟨(2078,2080),[23]⟩,
  ⟨(2089,2101),[28]⟩,
  ⟨(2129,2135),[20]⟩,
  ⟨(2140,2147),[12]⟩,
  ⟨(2154,2160),[4]⟩,
  ⟨(2169,2172),[27]⟩,
  ⟨(2172,2176),[11]⟩,
  ⟨(2177,2183),[9]⟩,
  ⟨(2423,2430),[15]⟩,
  ⟨(2434,2439),[21]⟩,
  ⟨(2445,2451),[24]⟩,
  ⟨(2447,2451),[17]⟩,
  ⟨(2479,2483),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R450
