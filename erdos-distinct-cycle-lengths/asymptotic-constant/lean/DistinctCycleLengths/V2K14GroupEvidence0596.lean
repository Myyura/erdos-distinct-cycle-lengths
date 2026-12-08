module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R596
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (309, 306), (302, 305), (342, 345), (298, 301), (309, 311), (273, 270), (315, 319), (309, 305), (305, 302), (279, 278), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1210),[0]⟩,
  ⟨(1205,1206),[22]⟩,
  ⟨(1224,1225),[3]⟩,
  ⟨(1228,1229),[9]⟩,
  ⟨(1419,1423),[2]⟩,
  ⟨(1421,1426),[6]⟩,
  ⟨(1464,1468),[28]⟩,
  ⟨(1499,1503),[1]⟩,
  ⟨(1520,1527),[19]⟩,
  ⟨(1570,1577),[7]⟩,
  ⟨(1608,1615),[18]⟩,
  ⟨(1619,1625),[14]⟩,
  ⟨(1807,1813),[25]⟩,
  ⟨(1816,1824),[16]⟩,
  ⟨(1824,1825),[4]⟩,
  ⟨(1836,1837),[10]⟩,
  ⟨(2083,2084),[24]⟩,
  ⟨(2092,2093),[8]⟩,
  ⟨(2094,2096),[12]⟩,
  ⟨(2110,2111),[5]⟩,
  ⟨(2135,2147),[15]⟩,
  ⟨(2152,2154),[27]⟩,
  ⟨(2163,2164),[23]⟩,
  ⟨(2182,2184),[11]⟩,
  ⟨(2407,2413),[26]⟩,
  ⟨(2423,2426),[20]⟩,
  ⟨(2424,2427),[21]⟩,
  ⟨(2424,2432),[17]⟩,
  ⟨(2451,2457),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R596
