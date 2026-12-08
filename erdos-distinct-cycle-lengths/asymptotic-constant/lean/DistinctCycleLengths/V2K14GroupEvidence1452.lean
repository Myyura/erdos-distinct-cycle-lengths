module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1452
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(331, 338), (285, 288), (315, 308), (353, 348), (295, 292), (326, 328), (279, 281), (318, 322), (294, 293), (300, 306), (299, 306), (256, 249)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1182,1198),[8]⟩,
  ⟨(1191,1202),[26]⟩,
  ⟨(1210,1224),[1]⟩,
  ⟨(1226,1230),[3]⟩,
  ⟨(1432,1434),[2]⟩,
  ⟨(1460,1470),[6]⟩,
  ⟨(1468,1476),[0]⟩,
  ⟨(1493,1498),[25]⟩,
  ⟨(1568,1572),[7]⟩,
  ⟨(1591,1596),[16]⟩,
  ⟨(1613,1624),[14]⟩,
  ⟨(1617,1622),[18]⟩,
  ⟨(1798,1801),[19]⟩,
  ⟨(1817,1820),[22]⟩,
  ⟨(1818,1822),[10]⟩,
  ⟨(1866,1878),[5]⟩,
  ⟨(2067,2072),[28]⟩,
  ⟨(2072,2082),[4]⟩,
  ⟨(2105,2110),[23]⟩,
  ⟨(2108,2109),[27]⟩,
  ⟨(2116,2120),[9]⟩,
  ⟨(2146,2154),[12]⟩,
  ⟨(2165,2170),[20]⟩,
  ⟨(2168,2182),[11]⟩,
  ⟨(2416,2427),[15]⟩,
  ⟨(2421,2438),[21]⟩,
  ⟨(2457,2468),[24]⟩,
  ⟨(2474,2476),[13]⟩,
  ⟨(2477,2480),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1452
