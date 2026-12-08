module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1066
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 254), (298, 318), (281, 282), (261, 262), (304, 317), (341, 337), (313, 314), (301, 314), (287, 308), (308, 321), (360, 337), (309, 310)]
def word : Nat → Nat := fun i => (masks0_72[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1214),[19]⟩,
  ⟨(1210,1246),[23]⟩,
  ⟨(1226,1239),[1]⟩,
  ⟨(1229,1247),[0]⟩,
  ⟨(1415,1416),[8]⟩,
  ⟨(1426,1433),[15]⟩,
  ⟨(1464,1479),[7]⟩,
  ⟨(1483,1488),[3]⟩,
  ⟨(1553,1561),[9]⟩,
  ⟨(1560,1572),[5]⟩,
  ⟨(1597,1617),[27]⟩,
  ⟨(1619,1631),[6]⟩,
  ⟨(1782,1832),[12]⟩,
  ⟨(1805,1806),[20]⟩,
  ⟨(1821,1873),[22]⟩,
  ⟨(1837,1872),[2]⟩,
  ⟨(2067,2106),[26]⟩,
  ⟨(2100,2109),[16]⟩,
  ⟨(2100,2134),[10]⟩,
  ⟨(2116,2169),[25]⟩,
  ⟨(2118,2144),[17]⟩,
  ⟨(2144,2190),[28]⟩,
  ⟨(2150,2171),[4]⟩,
  ⟨(2189,2191),[18]⟩,
  ⟨(2393,2459),[11]⟩,
  ⟨(2413,2424),[14]⟩,
  ⟨(2415,2428),[13]⟩,
  ⟨(2417,2438),[21]⟩,
  ⟨(2463,2464),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1066
