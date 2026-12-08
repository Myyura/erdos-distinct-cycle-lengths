module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R885
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 297), (345, 344), (307, 307), (292, 295), (252, 252), (289, 286), (326, 327), (288, 291), (244, 246), (286, 283), (309, 309), (283, 285)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1141,1149),[22]⟩,
  ⟨(1169,1172),[20]⟩,
  ⟨(1176,1178),[3]⟩,
  ⟨(1177,1184),[0]⟩,
  ⟨(1179,1183),[1]⟩,
  ⟨(1183,1185),[7]⟩,
  ⟨(1646,1647),[11]⟩,
  ⟨(1668,1678),[24]⟩,
  ⟨(1671,1673),[10]⟩,
  ⟨(1695,1702),[23]⟩,
  ⟨(1733,1734),[18]⟩,
  ⟨(1736,1737),[13]⟩,
  ⟨(1748,1753),[8]⟩,
  ⟨(1752,1763),[21]⟩,
  ⟨(1765,1766),[4]⟩,
  ⟨(1772,1777),[2]⟩,
  ⟨(1778,1779),[16]⟩,
  ⟨(1779,1780),[26]⟩,
  ⟨(1835,1840),[14]⟩,
  ⟨(1838,1840),[15]⟩,
  ⟨(1853,1855),[5]⟩,
  ⟨(1855,1856),[6]⟩,
  ⟨(2326,2328),[19]⟩,
  ⟨(2340,2345),[25]⟩,
  ⟨(2342,2350),[27]⟩,
  ⟨(2343,2346),[9]⟩,
  ⟨(2348,2350),[12]⟩,
  ⟨(2365,2369),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R885
