module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1411
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 319), (285, 284), (325, 327), (299, 303), (346, 347), (294, 292), (336, 339), (333, 329), (282, 283), (293, 295), (275, 279), (298, 296)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1197,1198),[3]⟩,
  ⟨(1223,1229),[1]⟩,
  ⟨(1225,1229),[8]⟩,
  ⟨(1244,1246),[26]⟩,
  ⟨(1479,1482),[25]⟩,
  ⟨(1496,1501),[6]⟩,
  ⟨(1519,1525),[2]⟩,
  ⟨(1527,1528),[14]⟩,
  ⟨(1547,1550),[16]⟩,
  ⟨(1559,1571),[7]⟩,
  ⟨(1567,1573),[18]⟩,
  ⟨(1622,1628),[0]⟩,
  ⟨(1756,1764),[10]⟩,
  ⟨(1850,1859),[5]⟩,
  ⟨(1854,1855),[22]⟩,
  ⟨(1905,1909),[19]⟩,
  ⟨(2091,2093),[28]⟩,
  ⟨(2106,2115),[11]⟩,
  ⟨(2125,2138),[12]⟩,
  ⟨(2148,2162),[9]⟩,
  ⟨(2150,2155),[23]⟩,
  ⟨(2156,2164),[20]⟩,
  ⟨(2169,2172),[4]⟩,
  ⟨(2194,2196),[27]⟩,
  ⟨(2383,2394),[13]⟩,
  ⟨(2436,2444),[21]⟩,
  ⟨(2477,2484),[17]⟩,
  ⟨(2508,2515),[24]⟩,
  ⟨(2516,2517),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1411
