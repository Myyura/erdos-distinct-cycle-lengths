module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1072
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(336, 310), (295, 300), (351, 371), (315, 319), (289, 291), (237, 234), (327, 319), (296, 297), (290, 317), (304, 281), (294, 296), (316, 314)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1187),[3]⟩,
  ⟨(1197,1214),[1]⟩,
  ⟨(1210,1241),[8]⟩,
  ⟨(1214,1217),[26]⟩,
  ⟨(1431,1437),[16]⟩,
  ⟨(1433,1458),[25]⟩,
  ⟨(1444,1478),[6]⟩,
  ⟨(1460,1479),[14]⟩,
  ⟨(1578,1602),[18]⟩,
  ⟨(1583,1600),[2]⟩,
  ⟨(1605,1619),[0]⟩,
  ⟨(1619,1636),[7]⟩,
  ⟨(1783,1811),[5]⟩,
  ⟨(1796,1838),[22]⟩,
  ⟨(1821,1847),[19]⟩,
  ⟨(1846,1856),[10]⟩,
  ⟨(2049,2104),[4]⟩,
  ⟨(2056,2057),[12]⟩,
  ⟨(2059,2063),[23]⟩,
  ⟨(2080,2104),[11]⟩,
  ⟨(2144,2155),[20]⟩,
  ⟨(2146,2176),[28]⟩,
  ⟨(2161,2213),[9]⟩,
  ⟨(2181,2182),[27]⟩,
  ⟨(2420,2435),[24]⟩,
  ⟨(2426,2445),[15]⟩,
  ⟨(2436,2483),[21]⟩,
  ⟨(2442,2443),[13]⟩,
  ⟨(2460,2472),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1072
