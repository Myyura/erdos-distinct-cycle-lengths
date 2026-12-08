module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1113
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 271), (335, 353), (266, 274), (278, 274), (174, 195), (278, 274), (266, 274), (323, 317), (347, 317), (323, 305), (276, 271), (288, 283)]
def word : Nat → Nat := fun i => (masks0_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(893,946),[13]⟩,
  ⟨(934,941),[14]⟩,
  ⟨(1102,1108),[0, 2]⟩,
  ⟨(1376,1401),[3]⟩,
  ⟨(1377,1388),[21]⟩,
  ⟨(1453,1502),[12]⟩,
  ⟨(1490,1501),[15]⟩,
  ⟨(1636,1640),[17, 19]⟩,
  ⟨(1638,1640),[1]⟩,
  ⟨(1648,1664),[18]⟩,
  ⟨(1676,1684),[7, 9]⟩,
  ⟨(1676,1696),[8]⟩,
  ⟨(1919,1940),[23]⟩,
  ⟨(1928,1943),[5]⟩,
  ⟨(1928,1955),[6]⟩,
  ⟨(1931,1940),[22]⟩,
  ⟨(1931,1964),[24]⟩,
  ⟨(1952,1955),[4]⟩,
  ⟨(1989,2034),[11]⟩,
  ⟨(2022,2037),[16]⟩,
  ⟨(2190,2192),[20]⟩,
  ⟨(2238,2252),[10]⟩,
  ⟨(2388,2416),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1113
