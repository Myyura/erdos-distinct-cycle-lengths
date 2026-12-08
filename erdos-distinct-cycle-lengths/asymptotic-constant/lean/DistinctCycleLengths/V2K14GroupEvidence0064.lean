module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R64
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(140, 141), (148, 149), (142, 143), (132, 133), (160, 161), (162, 163), (156, 157), (152, 153), (156, 157), (152, 153), (164, 165), (172, 173)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1208,1216),[3]⟩,
  ⟨(1224,1232),[1]⟩,
  ⟨(1232,1240),[26]⟩,
  ⟨(1240,1248),[8]⟩,
  ⟨(1436,1446),[18]⟩,
  ⟨(1452,1462),[7]⟩,
  ⟨(1468,1478),[14]⟩,
  ⟨(1540,1550),[0, 16]⟩,
  ⟨(1564,1574),[2]⟩,
  ⟨(1612,1622),[6, 25]⟩,
  ⟨(1824,1836),[10]⟩,
  ⟨(1832,1844),[22]⟩,
  ⟨(1840,1852),[5]⟩,
  ⟨(1848,1860),[19]⟩,
  ⟨(2092,2106),[11]⟩,
  ⟨(2100,2114),[20]⟩,
  ⟨(2116,2130),[9]⟩,
  ⟨(2148,2162),[27]⟩,
  ⟨(2164,2178),[12]⟩,
  ⟨(2172,2186),[28]⟩,
  ⟨(2180,2194),[4, 23]⟩,
  ⟨(2432,2448),[21]⟩,
  ⟨(2440,2456),[13, 17]⟩,
  ⟨(2448,2464),[15]⟩,
  ⟨(2464,2480),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R64
