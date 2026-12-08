module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R398
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(326, 328), (257, 256), (310, 312), (292, 296), (319, 320), (286, 284), (333, 336), (324, 320), (287, 288), (286, 288), (316, 320), (330, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1139,1140),[3]⟩,
  ⟨(1218,1224),[1]⟩,
  ⟨(1228,1232),[8]⟩,
  ⟨(1230,1232),[26]⟩,
  ⟨(1484,1485),[14]⟩,
  ⟨(1537,1540),[16]⟩,
  ⟨(1538,1544),[18]⟩,
  ⟨(1540,1543),[25]⟩,
  ⟨(1546,1552),[2]⟩,
  ⟨(1548,1560),[7]⟩,
  ⟨(1551,1556),[6]⟩,
  ⟨(1618,1624),[0]⟩,
  ⟨(1796,1797),[22]⟩,
  ⟨(1808,1816),[10]⟩,
  ⟨(1843,1852),[5]⟩,
  ⟨(1884,1888),[19]⟩,
  ⟨(2067,2076),[11]⟩,
  ⟨(2104,2112),[20]⟩,
  ⟨(2110,2112),[28]⟩,
  ⟨(2114,2128),[9]⟩,
  ⟨(2119,2132),[12]⟩,
  ⟨(2124,2129),[23]⟩,
  ⟨(2137,2140),[4]⟩,
  ⟨(2182,2184),[27]⟩,
  ⟨(2433,2444),[13]⟩,
  ⟨(2451,2452),[15]⟩,
  ⟨(2464,2472),[21]⟩,
  ⟨(2501,2508),[24]⟩,
  ⟨(2517,2524),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R398
