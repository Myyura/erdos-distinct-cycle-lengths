module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1500
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 297), (280, 282), (334, 334), (297, 297), (303, 304), (289, 290), (339, 339), (275, 272), (286, 289), (287, 288), (316, 316), (349, 353)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1187,1188),[26]⟩,
  ⟨(1190,1194),[3]⟩,
  ⟨(1195,1199),[1]⟩,
  ⟨(1235,1243),[8]⟩,
  ⟨(1437,1438),[14]⟩,
  ⟨(1479,1480),[16]⟩,
  ⟨(1488,1489),[18]⟩,
  ⟨(1515,1520),[25]⟩,
  ⟨(1552,1556),[7]⟩,
  ⟨(1580,1586),[6]⟩,
  ⟨(1618,1624),[2]⟩,
  ⟨(1621,1627),[0]⟩,
  ⟨(1803,1806),[22]⟩,
  ⟨(1824,1834),[10]⟩,
  ⟨(1825,1829),[5]⟩,
  ⟨(1850,1853),[19]⟩,
  ⟨(2074,2082),[11]⟩,
  ⟨(2078,2087),[23]⟩,
  ⟨(2092,2093),[20]⟩,
  ⟨(2117,2123),[12]⟩,
  ⟨(2127,2134),[28]⟩,
  ⟨(2130,2137),[27]⟩,
  ⟨(2143,2153),[4]⟩,
  ⟨(2155,2161),[9]⟩,
  ⟨(2438,2441),[24]⟩,
  ⟨(2439,2444),[21]⟩,
  ⟨(2454,2464),[13]⟩,
  ⟨(2466,2471),[15]⟩,
  ⟨(2495,2498),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1500
