module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R941
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 281), (296, 297), (284, 285), (264, 265), (320, 321), (325, 326), (304, 305), (304, 305), (312, 313), (345, 346), (329, 330), (312, 313)]
def word : Nat → Nat := fun i => (masks0_71[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1217,1221),[0]⟩,
  ⟨(1225,1229),[1]⟩,
  ⟨(1232,1236),[23]⟩,
  ⟨(1233,1237),[19]⟩,
  ⟨(1436,1441),[15]⟩,
  ⟨(1452,1457),[8]⟩,
  ⟨(1477,1482),[7]⟩,
  ⟨(1533,1538),[3]⟩,
  ⟨(1550,1555),[9]⟩,
  ⟨(1558,1563),[5]⟩,
  ⟨(1615,1620),[6, 27]⟩,
  ⟨(1818,1824),[20]⟩,
  ⟨(1825,1831),[22]⟩,
  ⟨(1850,1856),[2]⟩,
  ⟨(1857,1863),[12]⟩,
  ⟨(2085,2092),[16]⟩,
  ⟨(2101,2108),[17]⟩,
  ⟨(2117,2124),[10]⟩,
  ⟨(2157,2164),[26]⟩,
  ⟨(2158,2165),[18]⟩,
  ⟨(2182,2189),[4, 25, 28]⟩,
  ⟨(2442,2450),[14]⟩,
  ⟨(2443,2451),[13, 21]⟩,
  ⟨(2450,2458),[11]⟩,
  ⟨(2458,2466),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R941
