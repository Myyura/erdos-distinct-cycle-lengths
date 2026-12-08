module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R943
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 296), (332, 327), (312, 307), (256, 252), (297, 294), (293, 290), (290, 285), (314, 309), (294, 288), (248, 245), (350, 345), (288, 284)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1162,1180),[13]⟩,
  ⟨(1169,1185),[3]⟩,
  ⟨(1172,1191),[22]⟩,
  ⟨(1176,1193),[1]⟩,
  ⟨(1181,1197),[0]⟩,
  ⟨(1184,1202),[14]⟩,
  ⟨(1648,1673),[11]⟩,
  ⟨(1673,1700),[10]⟩,
  ⟨(1674,1696),[19]⟩,
  ⟨(1699,1723),[18]⟩,
  ⟨(1736,1758),[4]⟩,
  ⟨(1738,1765),[6]⟩,
  ⟨(1758,1783),[21]⟩,
  ⟨(1761,1790),[25]⟩,
  ⟨(1769,1796),[2]⟩,
  ⟨(1773,1799),[15]⟩,
  ⟨(1775,1801),[12]⟩,
  ⟨(1778,1804),[23]⟩,
  ⟨(1840,1866),[8]⟩,
  ⟨(1841,1869),[9]⟩,
  ⟨(1856,1883),[16]⟩,
  ⟨(1857,1886),[17]⟩,
  ⟨(2324,2357),[5]⟩,
  ⟨(2327,2362),[7]⟩,
  ⟨(2328,2363),[26]⟩,
  ⟨(2367,2403),[27]⟩,
  ⟨(2371,2404),[20]⟩,
  ⟨(2371,2407),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R943
