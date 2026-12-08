module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R644
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 292), (310, 310), (310, 312), (237, 240), (294, 296), (278, 275), (318, 321), (298, 299), (325, 326), (248, 251), (301, 299), (303, 307)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1141,1142),[1]⟩,
  ⟨(1146,1148),[3]⟩,
  ⟨(1174,1183),[7, 26]⟩,
  ⟨(1194,1195),[16]⟩,
  ⟨(1201,1207),[0]⟩,
  ⟨(1661,1668),[6]⟩,
  ⟨(1668,1669),[5]⟩,
  ⟨(1698,1714),[18]⟩,
  ⟨(1705,1715),[17]⟩,
  ⟨(1727,1731),[4]⟩,
  ⟨(1733,1735),[23]⟩,
  ⟨(1735,1737),[14]⟩,
  ⟨(1755,1764),[2]⟩,
  ⟨(1769,1776),[25]⟩,
  ⟨(1773,1779),[13]⟩,
  ⟨(1785,1792),[19]⟩,
  ⟨(1787,1798),[8]⟩,
  ⟨(1798,1799),[21]⟩,
  ⟨(1824,1829),[22]⟩,
  ⟨(1842,1844),[9]⟩,
  ⟨(1867,1875),[10]⟩,
  ⟨(2313,2322),[11]⟩,
  ⟨(2323,2333),[27]⟩,
  ⟨(2346,2350),[24]⟩,
  ⟨(2348,2360),[15]⟩,
  ⟨(2366,2375),[20]⟩,
  ⟨(2368,2372),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R644
