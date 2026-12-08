module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1481
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 307), (336, 341), (305, 303), (298, 304), (266, 240), (268, 284), (329, 326), (285, 305), (245, 257), (297, 271), (312, 304), (289, 286)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1148,1174),[22]⟩,
  ⟨(1154,1185),[7]⟩,
  ⟨(1159,1194),[3]⟩,
  ⟨(1162,1164),[20]⟩,
  ⟨(1174,1205),[1]⟩,
  ⟨(1187,1200),[0]⟩,
  ⟨(1642,1663),[11]⟩,
  ⟨(1662,1676),[10]⟩,
  ⟨(1695,1696),[24]⟩,
  ⟨(1708,1716),[23]⟩,
  ⟨(1728,1740),[13]⟩,
  ⟨(1730,1743),[18]⟩,
  ⟨(1731,1779),[8]⟩,
  ⟨(1745,1791),[4]⟩,
  ⟨(1757,1802),[21]⟩,
  ⟨(1762,1781),[16]⟩,
  ⟨(1766,1796),[2]⟩,
  ⟨(1780,1781),[26]⟩,
  ⟨(1811,1867),[14]⟩,
  ⟨(1812,1845),[15]⟩,
  ⟨(1831,1868),[6]⟩,
  ⟨(1853,1867),[5]⟩,
  ⟨(2322,2334),[19]⟩,
  ⟨(2340,2345),[9]⟩,
  ⟨(2347,2361),[25]⟩,
  ⟨(2349,2356),[12]⟩,
  ⟨(2357,2375),[27]⟩,
  ⟨(2359,2367),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1481
