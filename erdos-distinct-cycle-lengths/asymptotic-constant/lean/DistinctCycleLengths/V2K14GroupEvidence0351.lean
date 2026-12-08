module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R351
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 139), (346, 347), (346, 347), (345, 345), (345, 345), (288, 288), (276, 276), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278)]
def word : Nat → Nat := fun i => (masks0_65[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(967,968),[14]⟩,
  ⟨(969,972),[1]⟩,
  ⟨(1108,1112),[24]⟩,
  ⟨(1118,1120),[2]⟩,
  ⟨(1382,1385),[3]⟩,
  ⟨(1394,1397),[7]⟩,
  ⟨(1521,1524),[12]⟩,
  ⟨(1533,1536),[0]⟩,
  ⟨(1659,1663),[5, 8, 15]⟩,
  ⟨(1671,1675),[4, 9, 19]⟩,
  ⟨(1672,1676),[25]⟩,
  ⟨(1936,1941),[10, 17, 20]⟩,
  ⟨(1948,1953),[6, 16, 21]⟩,
  ⟨(2085,2088),[13]⟩,
  ⟨(2087,2092),[23]⟩,
  ⟨(2213,2219),[22]⟩,
  ⟨(2225,2231),[18]⟩,
  ⟨(2500,2504),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R351
