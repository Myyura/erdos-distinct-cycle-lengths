module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R841
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 304), (343, 342), (306, 306), (251, 251), (307, 307), (282, 277), (299, 303), (295, 299), (328, 329), (249, 253), (280, 276), (287, 289)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1155,1156),[16]⟩,
  ⟨(1159,1170),[26]⟩,
  ⟨(1173,1174),[1]⟩,
  ⟨(1178,1180),[3]⟩,
  ⟨(1185,1190),[7]⟩,
  ⟨(1200,1206),[0]⟩,
  ⟨(1653,1656),[6]⟩,
  ⟨(1667,1668),[5]⟩,
  ⟨(1688,1702),[18]⟩,
  ⟨(1700,1716),[17]⟩,
  ⟨(1725,1727),[13]⟩,
  ⟨(1739,1743),[23]⟩,
  ⟨(1768,1772),[4]⟩,
  ⟨(1770,1776),[14]⟩,
  ⟨(1771,1774),[2]⟩,
  ⟨(1771,1782),[8]⟩,
  ⟨(1772,1779),[19]⟩,
  ⟨(1785,1798),[25]⟩,
  ⟨(1841,1842),[22]⟩,
  ⟨(1843,1845),[10]⟩,
  ⟨(1855,1858),[21]⟩,
  ⟨(1857,1861),[9]⟩,
  ⟨(2329,2331),[24]⟩,
  ⟨(2339,2348),[11]⟩,
  ⟨(2351,2355),[12]⟩,
  ⟨(2359,2363),[27]⟩,
  ⟨(2360,2373),[20]⟩,
  ⟨(2370,2374),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R841
