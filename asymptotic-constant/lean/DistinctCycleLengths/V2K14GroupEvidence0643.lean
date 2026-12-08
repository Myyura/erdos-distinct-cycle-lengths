module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R643
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 291), (310, 310), (310, 312), (237, 240), (295, 297), (277, 274), (319, 322), (298, 299), (325, 326), (249, 252), (301, 299), (304, 308)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1141),[1]⟩,
  ⟨(1146,1148),[3]⟩,
  ⟨(1176,1185),[7, 26]⟩,
  ⟨(1194,1195),[16]⟩,
  ⟨(1202,1208),[0]⟩,
  ⟨(1663,1670),[6]⟩,
  ⟨(1667,1668),[5]⟩,
  ⟨(1702,1718),[18]⟩,
  ⟨(1706,1716),[17]⟩,
  ⟨(1728,1732),[4]⟩,
  ⟨(1733,1735),[23]⟩,
  ⟨(1734,1736),[14]⟩,
  ⟨(1757,1766),[2]⟩,
  ⟨(1770,1777),[25]⟩,
  ⟨(1775,1781),[13]⟩,
  ⟨(1787,1794),[19]⟩,
  ⟨(1788,1799),[8]⟩,
  ⟨(1797,1798),[21]⟩,
  ⟨(1824,1829),[22]⟩,
  ⟨(1843,1845),[9]⟩,
  ⟨(1869,1877),[10]⟩,
  ⟨(2314,2323),[11]⟩,
  ⟨(2325,2335),[27]⟩,
  ⟨(2345,2349),[24]⟩,
  ⟨(2350,2362),[15]⟩,
  ⟨(2369,2373),[12]⟩,
  ⟨(2369,2378),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R643
