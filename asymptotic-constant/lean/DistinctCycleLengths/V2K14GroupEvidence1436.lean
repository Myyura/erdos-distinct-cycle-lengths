module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1436
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 276), (317, 325), (271, 261), (293, 296), (310, 307), (354, 348), (293, 306), (303, 304), (285, 292), (301, 303), (322, 337), (324, 325)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1182,1205),[26]⟩,
  ⟨(1212,1220),[8]⟩,
  ⟨(1222,1245),[1]⟩,
  ⟨(1237,1243),[3]⟩,
  ⟨(1415,1431),[7]⟩,
  ⟨(1440,1441),[18]⟩,
  ⟨(1471,1475),[0]⟩,
  ⟨(1527,1554),[2]⟩,
  ⟨(1540,1549),[14]⟩,
  ⟨(1582,1592),[16]⟩,
  ⟨(1588,1606),[25]⟩,
  ⟨(1594,1619),[6]⟩,
  ⟨(1814,1851),[10]⟩,
  ⟨(1823,1836),[22]⟩,
  ⟨(1824,1841),[19]⟩,
  ⟨(1831,1832),[5]⟩,
  ⟨(2067,2068),[27]⟩,
  ⟨(2091,2124),[9]⟩,
  ⟨(2116,2146),[11]⟩,
  ⟨(2117,2133),[20]⟩,
  ⟨(2123,2147),[28]⟩,
  ⟨(2158,2189),[12]⟩,
  ⟨(2166,2177),[23]⟩,
  ⟨(2172,2190),[4]⟩,
  ⟨(2411,2431),[24]⟩,
  ⟨(2423,2438),[13]⟩,
  ⟨(2426,2472),[21]⟩,
  ⟨(2433,2453),[17]⟩,
  ⟨(2465,2472),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1436
