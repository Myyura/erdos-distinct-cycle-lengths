module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R443
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 304), (344, 343), (307, 307), (252, 252), (308, 307), (282, 278), (300, 304), (296, 300), (329, 330), (250, 253), (280, 277), (287, 289)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1158,1159),[16]⟩,
  ⟨(1162,1172),[26]⟩,
  ⟨(1176,1177),[1]⟩,
  ⟨(1181,1183),[3]⟩,
  ⟨(1189,1193),[7]⟩,
  ⟨(1203,1207),[0]⟩,
  ⟨(1656,1659),[6]⟩,
  ⟨(1671,1672),[5]⟩,
  ⟨(1693,1705),[18]⟩,
  ⟨(1706,1720),[17]⟩,
  ⟨(1728,1731),[13]⟩,
  ⟨(1744,1747),[23]⟩,
  ⟨(1772,1774),[4]⟩,
  ⟨(1775,1778),[2]⟩,
  ⟨(1775,1781),[14]⟩,
  ⟨(1776,1786),[8]⟩,
  ⟨(1777,1784),[19]⟩,
  ⟨(1791,1801),[25]⟩,
  ⟨(1845,1847),[22]⟩,
  ⟨(1847,1850),[10]⟩,
  ⟨(1860,1862),[21]⟩,
  ⟨(1862,1865),[9]⟩,
  ⟨(2334,2337),[24]⟩,
  ⟨(2345,2353),[11]⟩,
  ⟨(2357,2360),[12]⟩,
  ⟨(2366,2369),[27]⟩,
  ⟨(2366,2377),[20]⟩,
  ⟨(2376,2380),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R443
