module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1403
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 301), (398, 391), (302, 307), (248, 252), (282, 288), (302, 281), (304, 308), (278, 308), (346, 328), (246, 250), (276, 280), (282, 287)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1152,1173),[26]⟩,
  ⟨(1160,1177),[16]⟩,
  ⟨(1162,1183),[0]⟩,
  ⟨(1176,1180),[7]⟩,
  ⟨(1218,1224),[1]⟩,
  ⟨(1229,1248),[3]⟩,
  ⟨(1636,1638),[6]⟩,
  ⟨(1640,1693),[18]⟩,
  ⟨(1670,1671),[5]⟩,
  ⟨(1674,1726),[17]⟩,
  ⟨(1732,1737),[23]⟩,
  ⟨(1734,1756),[13]⟩,
  ⟨(1750,1782),[25]⟩,
  ⟨(1778,1783),[8]⟩,
  ⟨(1788,1805),[2]⟩,
  ⟨(1798,1806),[4]⟩,
  ⟨(1804,1844),[19]⟩,
  ⟨(1826,1841),[14]⟩,
  ⟨(1896,1902),[9]⟩,
  ⟨(1897,1902),[21]⟩,
  ⟨(1901,1908),[10]⟩,
  ⟨(1902,1908),[22]⟩,
  ⟨(2330,2344),[24]⟩,
  ⟨(2343,2354),[12]⟩,
  ⟨(2362,2413),[20]⟩,
  ⟨(2376,2404),[27]⟩,
  ⟨(2396,2422),[15]⟩,
  ⟨(2398,2422),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1403
