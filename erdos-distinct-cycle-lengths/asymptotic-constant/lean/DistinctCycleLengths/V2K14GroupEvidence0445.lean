module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R445
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 305), (344, 343), (307, 307), (252, 252), (308, 307), (281, 277), (301, 305), (297, 301), (329, 330), (251, 254), (280, 277), (288, 290)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1159,1160),[16]⟩,
  ⟨(1165,1175),[26]⟩,
  ⟨(1177,1178),[1]⟩,
  ⟨(1181,1183),[3]⟩,
  ⟨(1190,1194),[7]⟩,
  ⟨(1205,1209),[0]⟩,
  ⟨(1657,1660),[6]⟩,
  ⟨(1672,1673),[5]⟩,
  ⟨(1697,1709),[18]⟩,
  ⟨(1710,1724),[17]⟩,
  ⟨(1730,1733),[13]⟩,
  ⟨(1744,1747),[23]⟩,
  ⟨(1774,1776),[4]⟩,
  ⟨(1776,1779),[2]⟩,
  ⟨(1777,1783),[14]⟩,
  ⟨(1779,1789),[8]⟩,
  ⟨(1780,1787),[19]⟩,
  ⟨(1794,1804),[25]⟩,
  ⟨(1846,1848),[22]⟩,
  ⟨(1849,1852),[10]⟩,
  ⟨(1861,1863),[21]⟩,
  ⟨(1864,1867),[9]⟩,
  ⟨(2336,2339),[24]⟩,
  ⟨(2348,2356),[11]⟩,
  ⟨(2359,2362),[12]⟩,
  ⟨(2368,2371),[27]⟩,
  ⟨(2371,2382),[20]⟩,
  ⟨(2378,2382),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R445
