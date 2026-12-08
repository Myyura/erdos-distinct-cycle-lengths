module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R89
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(140, 141), (148, 149), (142, 143), (132, 133), (160, 161), (172, 173), (152, 153), (152, 153), (156, 157), (162, 163), (164, 165), (156, 157)]
def word : Nat → Nat := fun i => (masks0_72[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1212,1220),[19]⟩,
  ⟨(1224,1232),[1]⟩,
  ⟨(1232,1240),[23]⟩,
  ⟨(1236,1244),[0]⟩,
  ⟨(1436,1446),[15]⟩,
  ⟨(1452,1462),[8]⟩,
  ⟨(1496,1506),[7]⟩,
  ⟨(1512,1522),[3]⟩,
  ⟨(1536,1546),[5]⟩,
  ⟨(1568,1578),[9]⟩,
  ⟨(1612,1622),[6, 27]⟩,
  ⟨(1796,1808),[20]⟩,
  ⟨(1836,1848),[12]⟩,
  ⟨(1844,1856),[22]⟩,
  ⟨(1868,1880),[2]⟩,
  ⟨(2100,2114),[17]⟩,
  ⟨(2104,2118),[16]⟩,
  ⟨(2116,2130),[10]⟩,
  ⟨(2136,2150),[26]⟩,
  ⟨(2160,2174),[28]⟩,
  ⟨(2176,2190),[18]⟩,
  ⟨(2180,2194),[4, 25]⟩,
  ⟨(2420,2436),[14]⟩,
  ⟨(2440,2456),[13, 21]⟩,
  ⟨(2448,2464),[11]⟩,
  ⟨(2476,2492),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R89
