module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1069
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 298), (393, 368), (283, 307), (252, 228), (292, 296), (290, 286), (310, 309), (288, 292), (326, 327), (244, 247), (286, 283), (307, 309)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1160,1180),[7]⟩,
  ⟨(1165,1175),[26]⟩,
  ⟨(1170,1174),[16]⟩,
  ⟨(1177,1210),[0]⟩,
  ⟨(1177,1226),[1]⟩,
  ⟨(1208,1210),[3]⟩,
  ⟨(1649,1650),[5]⟩,
  ⟨(1649,1671),[6]⟩,
  ⟨(1672,1681),[17]⟩,
  ⟨(1681,1693),[18]⟩,
  ⟨(1712,1734),[23]⟩,
  ⟨(1728,1767),[25]⟩,
  ⟨(1761,1763),[13]⟩,
  ⟨(1773,1778),[8]⟩,
  ⟨(1781,1828),[14]⟩,
  ⟨(1791,1813),[2]⟩,
  ⟨(1804,1806),[19]⟩,
  ⟨(1804,1821),[4]⟩,
  ⟨(1867,1884),[21]⟩,
  ⟨(1881,1902),[9]⟩,
  ⟨(1887,1889),[22]⟩,
  ⟨(1903,1905),[10]⟩,
  ⟨(2326,2353),[12]⟩,
  ⟨(2327,2330),[24]⟩,
  ⟨(2348,2364),[27]⟩,
  ⟨(2372,2417),[11]⟩,
  ⟨(2395,2415),[15]⟩,
  ⟨(2402,2415),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1069
