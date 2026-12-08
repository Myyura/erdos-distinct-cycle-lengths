module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R886
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 296), (350, 345), (312, 307), (298, 294), (256, 252), (293, 288), (332, 327), (294, 290), (248, 245), (290, 285), (314, 309), (288, 284)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1146,1162),[22]⟩,
  ⟨(1172,1191),[20]⟩,
  ⟨(1178,1196),[3]⟩,
  ⟨(1181,1198),[0]⟩,
  ⟨(1182,1200),[1]⟩,
  ⟨(1185,1203),[7]⟩,
  ⟨(1648,1673),[11]⟩,
  ⟨(1673,1699),[10]⟩,
  ⟨(1674,1698),[24]⟩,
  ⟨(1699,1724),[23]⟩,
  ⟨(1736,1763),[18]⟩,
  ⟨(1738,1765),[13]⟩,
  ⟨(1752,1777),[8]⟩,
  ⟨(1759,1784),[21]⟩,
  ⟨(1767,1794),[4]⟩,
  ⟨(1775,1802),[2]⟩,
  ⟨(1780,1807),[16]⟩,
  ⟨(1781,1808),[26]⟩,
  ⟨(1840,1867),[14]⟩,
  ⟨(1841,1869),[15]⟩,
  ⟨(1856,1884),[5]⟩,
  ⟨(1857,1886),[6]⟩,
  ⟨(2329,2365),[19]⟩,
  ⟨(2345,2380),[25]⟩,
  ⟨(2346,2381),[9]⟩,
  ⟨(2348,2382),[27]⟩,
  ⟨(2351,2387),[12]⟩,
  ⟨(2369,2405),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R886
