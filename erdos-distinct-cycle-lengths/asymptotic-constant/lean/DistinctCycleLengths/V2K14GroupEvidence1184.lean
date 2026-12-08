module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1184
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(331, 305), (255, 256), (336, 361), (291, 314), (318, 316), (284, 282), (327, 327), (271, 269), (255, 254), (336, 343), (302, 299), (323, 301)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1206),[1]⟩,
  ⟨(1185,1187),[8]⟩,
  ⟨(1189,1193),[26]⟩,
  ⟨(1211,1242),[3]⟩,
  ⟨(1405,1435),[25]⟩,
  ⟨(1426,1432),[14]⟩,
  ⟨(1466,1480),[16]⟩,
  ⟨(1540,1561),[7]⟩,
  ⟨(1543,1544),[2]⟩,
  ⟨(1552,1572),[6]⟩,
  ⟨(1565,1592),[18]⟩,
  ⟨(1610,1635),[0]⟩,
  ⟨(1728,1749),[22]⟩,
  ⟨(1729,1757),[10]⟩,
  ⟨(1866,1870),[19]⟩,
  ⟨(1906,1907),[5]⟩,
  ⟨(1983,2037),[23]⟩,
  ⟨(2078,2083),[28]⟩,
  ⟨(2079,2081),[11]⟩,
  ⟨(2084,2127),[9]⟩,
  ⟨(2109,2158),[20]⟩,
  ⟨(2113,2135),[12]⟩,
  ⟨(2130,2174),[4]⟩,
  ⟨(2149,2170),[27]⟩,
  ⟨(2405,2426),[15]⟩,
  ⟨(2413,2424),[24]⟩,
  ⟨(2414,2436),[21]⟩,
  ⟨(2458,2459),[13]⟩,
  ⟨(2458,2465),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1184
