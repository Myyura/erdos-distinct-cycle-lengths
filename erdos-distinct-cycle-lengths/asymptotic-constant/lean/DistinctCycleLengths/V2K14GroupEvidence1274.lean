module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1274
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(310, 310), (294, 292), (310, 312), (278, 275), (301, 299), (294, 296), (298, 299), (318, 321), (242, 246), (325, 326), (303, 307), (243, 245)]
def word : Nat → Nat := fun i => (masks0_94[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1123,1124),[7]⟩,
  ⟨(1159,1167),[11]⟩,
  ⟨(1164,1166),[0]⟩,
  ⟨(1189,1199),[20]⟩,
  ⟨(1194,1195),[14]⟩,
  ⟨(1201,1207),[1]⟩,
  ⟨(1661,1668),[10]⟩,
  ⟨(1668,1669),[8]⟩,
  ⟨(1698,1714),[24]⟩,
  ⟨(1705,1715),[22]⟩,
  ⟨(1737,1746),[9]⟩,
  ⟨(1745,1749),[2]⟩,
  ⟨(1748,1751),[6]⟩,
  ⟨(1757,1762),[15]⟩,
  ⟨(1758,1763),[25]⟩,
  ⟨(1763,1767),[21]⟩,
  ⟨(1772,1782),[12]⟩,
  ⟨(1784,1792),[18]⟩,
  ⟨(1798,1799),[3]⟩,
  ⟨(1824,1829),[5]⟩,
  ⟨(1842,1844),[17]⟩,
  ⟨(1867,1875),[19]⟩,
  ⟨(2316,2324),[13]⟩,
  ⟨(2320,2331),[26]⟩,
  ⟨(2338,2345),[16]⟩,
  ⟨(2343,2344),[4]⟩,
  ⟨(2371,2378),[27]⟩,
  ⟨(2376,2390),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1274
