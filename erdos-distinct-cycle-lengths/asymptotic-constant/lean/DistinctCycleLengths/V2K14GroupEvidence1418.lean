module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1418
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 298), (393, 368), (283, 307), (252, 228), (292, 296), (286, 283), (288, 292), (310, 309), (326, 327), (290, 286), (244, 247), (307, 309)]
def word : Nat → Nat := fun i => (masks0_99[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1143,1158),[7]⟩,
  ⟨(1170,1174),[18]⟩,
  ⟨(1177,1210),[0]⟩,
  ⟨(1180,1230),[3]⟩,
  ⟨(1187,1192),[24]⟩,
  ⟨(1205,1206),[1]⟩,
  ⟨(1649,1650),[5]⟩,
  ⟨(1649,1671),[6]⟩,
  ⟨(1672,1681),[16]⟩,
  ⟨(1681,1693),[17]⟩,
  ⟨(1729,1756),[25]⟩,
  ⟨(1741,1744),[13]⟩,
  ⟨(1750,1784),[23]⟩,
  ⟨(1751,1761),[8]⟩,
  ⟨(1778,1824),[14]⟩,
  ⟨(1794,1817),[4]⟩,
  ⟨(1801,1817),[2]⟩,
  ⟨(1808,1809),[19]⟩,
  ⟨(1867,1884),[10]⟩,
  ⟨(1881,1902),[21]⟩,
  ⟨(1887,1889),[11]⟩,
  ⟨(1903,1905),[22]⟩,
  ⟨(2304,2336),[12]⟩,
  ⟨(2347,2349),[26]⟩,
  ⟨(2352,2391),[9]⟩,
  ⟨(2368,2390),[27]⟩,
  ⟨(2392,2411),[15]⟩,
  ⟨(2405,2419),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1418
