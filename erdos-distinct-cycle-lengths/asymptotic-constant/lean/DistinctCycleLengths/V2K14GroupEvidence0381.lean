module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R381
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (309, 306), (302, 305), (342, 345), (298, 301), (309, 311), (260, 260), (315, 319), (309, 305), (305, 302), (273, 270), (279, 278)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1189),[26]⟩,
  ⟨(1221,1224),[1]⟩,
  ⟨(1224,1225),[3]⟩,
  ⟨(1228,1229),[8]⟩,
  ⟨(1419,1423),[2]⟩,
  ⟨(1421,1426),[6]⟩,
  ⟨(1483,1485),[25]⟩,
  ⟨(1483,1488),[0]⟩,
  ⟨(1537,1546),[16]⟩,
  ⟨(1557,1559),[7]⟩,
  ⟨(1608,1615),[18]⟩,
  ⟨(1619,1625),[14]⟩,
  ⟨(1799,1805),[19]⟩,
  ⟨(1804,1806),[22]⟩,
  ⟨(1831,1833),[5]⟩,
  ⟨(1848,1856),[10]⟩,
  ⟨(2085,2092),[28]⟩,
  ⟨(2092,2093),[9]⟩,
  ⟨(2094,2096),[12]⟩,
  ⟨(2102,2104),[4]⟩,
  ⟨(2144,2148),[20]⟩,
  ⟨(2152,2154),[27]⟩,
  ⟨(2163,2164),[23]⟩,
  ⟨(2173,2178),[11]⟩,
  ⟨(2410,2415),[24]⟩,
  ⟨(2414,2425),[15]⟩,
  ⟨(2424,2427),[21]⟩,
  ⟨(2424,2432),[17]⟩,
  ⟨(2460,2463),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R381
