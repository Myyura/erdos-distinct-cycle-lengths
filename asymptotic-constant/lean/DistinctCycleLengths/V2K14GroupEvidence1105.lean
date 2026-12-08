module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1105
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 272), (265, 263), (320, 315), (300, 283), (298, 297), (306, 302), (302, 290), (329, 346), (328, 323), (335, 317), (350, 321), (278, 321)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1187,1232),[3]⟩,
  ⟨(1214,1236),[8]⟩,
  ⟨(1220,1226),[14]⟩,
  ⟨(1222,1226),[2]⟩,
  ⟨(1420,1443),[0]⟩,
  ⟨(1429,1494),[1]⟩,
  ⟨(1457,1474),[7]⟩,
  ⟨(1506,1572),[5]⟩,
  ⟨(1552,1553),[21]⟩,
  ⟨(1566,1590),[25]⟩,
  ⟨(1576,1622),[19]⟩,
  ⟨(1620,1628),[28]⟩,
  ⟨(1783,1812),[17]⟩,
  ⟨(1816,1884),[9]⟩,
  ⟨(1822,1858),[22]⟩,
  ⟨(1843,1858),[6]⟩,
  ⟨(2085,2104),[10]⟩,
  ⟨(2086,2098),[4]⟩,
  ⟨(2100,2152),[11]⟩,
  ⟨(2110,2143),[15]⟩,
  ⟨(2129,2184),[16]⟩,
  ⟨(2148,2156),[18]⟩,
  ⟨(2162,2182),[13]⟩,
  ⟨(2181,2182),[24]⟩,
  ⟨(2414,2415),[26]⟩,
  ⟨(2429,2484),[27]⟩,
  ⟨(2437,2516),[12]⟩,
  ⟨(2438,2439),[20]⟩,
  ⟨(2438,2492),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1105
