module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1542
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 281), (323, 330), (322, 331), (327, 328), (323, 328), (324, 330), (321, 333), (299, 279), (319, 329), (302, 281), (321, 327), (304, 284)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1218,1248),[15]⟩,
  ⟨(1219,1244),[26]⟩,
  ⟨(1224,1248),[0]⟩,
  ⟨(1225,1248),[6]⟩,
  ⟨(1584,1602),[22]⟩,
  ⟨(1588,1602),[7]⟩,
  ⟨(1590,1596),[1]⟩,
  ⟨(1592,1593),[13]⟩,
  ⟨(1592,1594),[17]⟩,
  ⟨(1592,1605),[3]⟩,
  ⟨(1594,1602),[2, 8]⟩,
  ⟨(1879,1894),[11]⟩,
  ⟨(1880,1898),[16]⟩,
  ⟨(1881,1888),[5]⟩,
  ⟨(1882,1888),[25]⟩,
  ⟨(2155,2186),[27]⟩,
  ⟨(2160,2196),[18]⟩,
  ⟨(2161,2190),[28]⟩,
  ⟨(2161,2194),[14]⟩,
  ⟨(2163,2194),[19]⟩,
  ⟨(2163,2200),[20]⟩,
  ⟨(2164,2188),[23]⟩,
  ⟨(2167,2196),[4]⟩,
  ⟨(2528,2538),[24]⟩,
  ⟨(2537,2538),[21]⟩,
  ⟨(2538,2542),[10]⟩,
  ⟨(2541,2544),[12]⟩,
  ⟨(2580,2636),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1542
