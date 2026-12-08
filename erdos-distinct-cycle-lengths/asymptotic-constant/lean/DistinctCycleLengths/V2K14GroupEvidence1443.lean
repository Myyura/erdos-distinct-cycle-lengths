module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1443
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 300), (344, 355), (307, 310), (291, 303), (244, 258), (283, 301), (333, 321), (295, 286), (254, 237), (273, 283), (311, 322), (297, 277)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1121,1179),[22]⟩,
  ⟨(1158,1196),[3]⟩,
  ⟨(1162,1192),[20]⟩,
  ⟨(1179,1204),[1]⟩,
  ⟨(1188,1203),[7]⟩,
  ⟨(1190,1192),[0]⟩,
  ⟨(1642,1659),[11]⟩,
  ⟨(1658,1689),[10]⟩,
  ⟨(1683,1692),[24]⟩,
  ⟨(1708,1713),[23]⟩,
  ⟨(1719,1752),[18]⟩,
  ⟨(1741,1751),[13]⟩,
  ⟨(1756,1786),[4]⟩,
  ⟨(1757,1777),[21]⟩,
  ⟨(1766,1773),[8]⟩,
  ⟨(1774,1822),[16]⟩,
  ⟨(1784,1793),[26]⟩,
  ⟨(1788,1789),[2]⟩,
  ⟨(1843,1866),[14]⟩,
  ⟨(1849,1884),[5]⟩,
  ⟨(1850,1859),[15]⟩,
  ⟨(1865,1868),[6]⟩,
  ⟨(2329,2336),[19]⟩,
  ⟨(2341,2353),[25]⟩,
  ⟨(2349,2377),[12]⟩,
  ⟨(2362,2363),[27]⟩,
  ⟨(2363,2371),[9]⟩,
  ⟨(2372,2412),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1443
