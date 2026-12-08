module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1531
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 297), (275, 272), (321, 316), (297, 295), (305, 305), (305, 307), (353, 357), (269, 269), (295, 298), (284, 288), (328, 333), (350, 348)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1183,1185),[3]⟩,
  ⟨(1201,1212),[26]⟩,
  ⟨(1203,1207),[1]⟩,
  ⟨(1246,1247),[8]⟩,
  ⟨(1440,1441),[14]⟩,
  ⟨(1465,1466),[18]⟩,
  ⟨(1504,1509),[16]⟩,
  ⟨(1547,1555),[25]⟩,
  ⟨(1561,1563),[7]⟩,
  ⟨(1620,1633),[6]⟩,
  ⟨(1623,1624),[0]⟩,
  ⟨(1626,1627),[2]⟩,
  ⟨(1818,1819),[22]⟩,
  ⟨(1838,1846),[5]⟩,
  ⟨(1840,1843),[10]⟩,
  ⟨(1858,1862),[19]⟩,
  ⟨(2078,2079),[20]⟩,
  ⟨(2094,2096),[23]⟩,
  ⟨(2104,2114),[11]⟩,
  ⟨(2119,2121),[27]⟩,
  ⟨(2122,2124),[28]⟩,
  ⟨(2167,2174),[4]⟩,
  ⟨(2167,2183),[12]⟩,
  ⟨(2174,2176),[9]⟩,
  ⟨(2451,2459),[21]⟩,
  ⟨(2469,2475),[15]⟩,
  ⟨(2471,2482),[24]⟩,
  ⟨(2475,2482),[13]⟩,
  ⟨(2518,2522),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1531
