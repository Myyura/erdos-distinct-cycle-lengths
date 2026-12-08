module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1479
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 262), (343, 319), (289, 289), (269, 283), (168, 166), (269, 283), (280, 268), (347, 311), (309, 365), (323, 360), (276, 270), (293, 279)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(892,936),[14]⟩,
  ⟨(908,995),[13]⟩,
  ⟨(1097,1113),[0]⟩,
  ⟨(1100,1118),[2]⟩,
  ⟨(1378,1422),[7]⟩,
  ⟨(1387,1388),[17]⟩,
  ⟨(1474,1555),[12]⟩,
  ⟨(1481,1541),[15]⟩,
  ⟨(1628,1676),[21]⟩,
  ⟨(1629,1655),[1]⟩,
  ⟨(1629,1658),[3]⟩,
  ⟨(1649,1663),[23]⟩,
  ⟨(1655,1687),[22]⟩,
  ⟨(1668,1687),[5]⟩,
  ⟨(1681,1696),[4]⟩,
  ⟨(1891,1933),[9]⟩,
  ⟨(1897,1957),[8]⟩,
  ⟨(1918,1941),[19]⟩,
  ⟨(1935,1946),[18]⟩,
  ⟨(1945,1952),[20]⟩,
  ⟨(1956,1958),[10]⟩,
  ⟨(1985,2110),[11]⟩,
  ⟨(2023,2073),[16]⟩,
  ⟨(2187,2222),[6]⟩,
  ⟨(2208,2210),[24]⟩,
  ⟨(2429,2478),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1479
