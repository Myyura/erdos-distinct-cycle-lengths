module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1482
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 308), (347, 353), (314, 300), (292, 311), (242, 249), (296, 266), (344, 301), (302, 294), (221, 280), (286, 273), (305, 316), (321, 253)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1188),[22]⟩,
  ⟨(1149,1189),[20]⟩,
  ⟨(1172,1234),[0]⟩,
  ⟨(1177,1183),[1]⟩,
  ⟨(1178,1199),[7]⟩,
  ⟨(1182,1183),[3]⟩,
  ⟨(1632,1658),[11]⟩,
  ⟨(1666,1676),[10]⟩,
  ⟨(1683,1703),[24]⟩,
  ⟨(1689,1773),[13]⟩,
  ⟨(1691,1747),[23]⟩,
  ⟨(1694,1762),[18]⟩,
  ⟨(1727,1833),[2]⟩,
  ⟨(1739,1802),[4]⟩,
  ⟨(1767,1924),[15]⟩,
  ⟨(1771,1784),[8]⟩,
  ⟨(1775,1816),[26]⟩,
  ⟨(1780,1794),[21]⟩,
  ⟨(1786,1799),[16]⟩,
  ⟨(1796,1917),[6]⟩,
  ⟨(1833,1888),[14]⟩,
  ⟨(1862,1881),[5]⟩,
  ⟨(2244,2412),[19]⟩,
  ⟨(2326,2383),[9]⟩,
  ⟨(2342,2419),[17]⟩,
  ⟨(2348,2361),[25]⟩,
  ⟨(2355,2365),[12]⟩,
  ⟨(2381,2388),[27]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1482
