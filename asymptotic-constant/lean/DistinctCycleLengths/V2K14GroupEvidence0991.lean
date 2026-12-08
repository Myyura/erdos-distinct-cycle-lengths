module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R991
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(147, 148), (141, 140), (173, 170), (151, 150), (151, 152), (130, 134), (169, 172), (137, 136), (141, 144), (167, 168), (145, 148), (170, 176)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1176),[1]⟩,
  ⟨(1222,1224),[3]⟩,
  ⟨(1226,1244),[8]⟩,
  ⟨(1228,1240),[26]⟩,
  ⟨(1412,1416),[14]⟩,
  ⟨(1428,1440),[16]⟩,
  ⟨(1446,1476),[25]⟩,
  ⟨(1544,1550),[18]⟩,
  ⟨(1562,1568),[7]⟩,
  ⟨(1562,1596),[6]⟩,
  ⟨(1596,1612),[2]⟩,
  ⟨(1620,1636),[0]⟩,
  ⟨(1782,1792),[22]⟩,
  ⟨(1790,1812),[10]⟩,
  ⟨(1826,1840),[5]⟩,
  ⟨(1890,1908),[19]⟩,
  ⟨(2034,2060),[23]⟩,
  ⟨(2092,2112),[11]⟩,
  ⟨(2108,2136),[12]⟩,
  ⟨(2128,2130),[20]⟩,
  ⟨(2142,2152),[9]⟩,
  ⟨(2148,2164),[28]⟩,
  ⟨(2150,2180),[4]⟩,
  ⟨(2172,2188),[27]⟩,
  ⟨(2386,2408),[24]⟩,
  ⟨(2444,2460),[15]⟩,
  ⟨(2444,2468),[17]⟩,
  ⟨(2448,2476),[13]⟩,
  ⟨(2454,2476),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R991
