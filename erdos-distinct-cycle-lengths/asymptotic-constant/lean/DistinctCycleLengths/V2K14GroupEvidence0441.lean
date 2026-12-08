module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R441
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 300), (345, 344), (307, 307), (294, 298), (252, 252), (288, 284), (327, 328), (290, 294), (246, 249), (285, 282), (310, 309), (284, 286)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1147,1157),[22]⟩,
  ⟨(1169,1173),[20]⟩,
  ⟨(1178,1179),[3]⟩,
  ⟨(1182,1191),[0]⟩,
  ⟨(1183,1187),[1]⟩,
  ⟨(1184,1186),[7]⟩,
  ⟨(1649,1651),[11]⟩,
  ⟨(1674,1675),[10]⟩,
  ⟨(1676,1688),[24]⟩,
  ⟨(1702,1711),[23]⟩,
  ⟨(1736,1738),[18]⟩,
  ⟨(1738,1740),[13]⟩,
  ⟨(1754,1761),[8]⟩,
  ⟨(1761,1776),[21]⟩,
  ⟨(1767,1769),[4]⟩,
  ⟨(1777,1782),[2]⟩,
  ⟨(1782,1783),[16]⟩,
  ⟨(1783,1785),[26]⟩,
  ⟨(1841,1843),[15]⟩,
  ⟨(1841,1848),[14]⟩,
  ⟨(1856,1858),[6]⟩,
  ⟨(1858,1861),[5]⟩,
  ⟨(2330,2333),[19]⟩,
  ⟨(2346,2354),[25]⟩,
  ⟨(2349,2352),[9]⟩,
  ⟨(2351,2362),[27]⟩,
  ⟨(2354,2357),[12]⟩,
  ⟨(2370,2374),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R441
