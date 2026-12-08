module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R462
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 282), (297, 298), (285, 286), (265, 266), (321, 322), (325, 326), (313, 314), (305, 306), (313, 314), (305, 306), (329, 330), (345, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1212,1216),[3]⟩,
  ⟨(1228,1232),[1]⟩,
  ⟨(1236,1240),[26]⟩,
  ⟨(1244,1248),[8]⟩,
  ⟨(1441,1446),[18]⟩,
  ⟨(1457,1462),[7]⟩,
  ⟨(1473,1478),[14]⟩,
  ⟨(1545,1550),[0, 16]⟩,
  ⟨(1569,1574),[2]⟩,
  ⟨(1617,1622),[6, 25]⟩,
  ⟨(1830,1836),[10]⟩,
  ⟨(1838,1844),[22]⟩,
  ⟨(1846,1852),[5]⟩,
  ⟨(1854,1860),[19]⟩,
  ⟨(2099,2106),[11]⟩,
  ⟨(2107,2114),[20]⟩,
  ⟨(2123,2130),[9]⟩,
  ⟨(2155,2162),[27]⟩,
  ⟨(2171,2178),[12]⟩,
  ⟨(2179,2186),[28]⟩,
  ⟨(2187,2194),[4, 23]⟩,
  ⟨(2440,2448),[21]⟩,
  ⟨(2448,2456),[13, 17]⟩,
  ⟨(2456,2464),[15]⟩,
  ⟨(2472,2480),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R462
