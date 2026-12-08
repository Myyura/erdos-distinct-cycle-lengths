module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R798
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 300), (295, 297), (360, 361), (278, 276), (292, 294), (250, 249), (289, 287), (272, 270), (273, 275), (291, 291), (303, 301), (314, 314)]
def word : Nat → Nat := fun i => (masks0_91[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1146,1148),[22]⟩,
  ⟨(1155,1158),[6]⟩,
  ⟨(1158,1162),[1]⟩,
  ⟨(1178,1182),[3, 7]⟩,
  ⟨(1207,1210),[14]⟩,
  ⟨(1655,1656),[25]⟩,
  ⟨(1667,1668),[21]⟩,
  ⟨(1673,1678),[26]⟩,
  ⟨(1711,1714),[4]⟩,
  ⟨(1723,1726),[0]⟩,
  ⟨(1730,1732),[24]⟩,
  ⟨(1752,1756),[5]⟩,
  ⟨(1754,1755),[2]⟩,
  ⟨(1766,1770),[10]⟩,
  ⟨(1778,1780),[15]⟩,
  ⟨(1788,1789),[18]⟩,
  ⟨(1807,1810),[20]⟩,
  ⟨(1813,1814),[8]⟩,
  ⟨(1813,1816),[16]⟩,
  ⟨(1836,1839),[13]⟩,
  ⟨(1842,1845),[9]⟩,
  ⟨(2273,2274),[23]⟩,
  ⟨(2324,2326),[27]⟩,
  ⟨(2340,2344),[12]⟩,
  ⟨(2362,2364),[17]⟩,
  ⟨(2366,2368),[19]⟩,
  ⟨(2392,2395),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R798
