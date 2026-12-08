module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1596
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 292), (289, 284), (291, 287), (286, 292), (284, 291), (286, 291), (288, 290), (289, 286), (289, 287), (297, 294), (300, 297), (291, 287), (289, 290), (296, 296), (302, 290)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1160,1174),[0]⟩,
  ⟨(1162,1169),[28]⟩,
  ⟨(1163,1175),[2]⟩,
  ⟨(1168,1172),[42]⟩,
  ⟨(1170,1176),[27]⟩,
  ⟨(1437,1446),[3]⟩,
  ⟨(1439,1445),[7]⟩,
  ⟨(1738,1749),[29]⟩,
  ⟨(1741,1759),[26]⟩,
  ⟨(1742,1747),[14]⟩,
  ⟨(1743,1745),[1]⟩,
  ⟨(1744,1748),[41]⟩,
  ⟨(2018,2046),[32]⟩,
  ⟨(2022,2044),[10]⟩,
  ⟨(2024,2034),[31]⟩,
  ⟨(2024,2043),[4]⟩,
  ⟨(2025,2037),[8]⟩,
  ⟨(2025,2045),[47]⟩,
  ⟨(2026,2046),[18]⟩,
  ⟨(2027,2039),[33]⟩,
  ⟨(2028,2032),[9]⟩,
  ⟨(2029,2038),[37]⟩,
  ⟨(2031,2042),[21, 43]⟩,
  ⟨(2032,2034),[17]⟩,
  ⟨(2033,2036),[5, 35]⟩,
  ⟨(2033,2040),[22]⟩,
  ⟨(2034,2035),[6, 36]⟩,
  ⟨(2035,2036),[23]⟩,
  ⟨(2035,2039),[19]⟩,
  ⟨(2315,2331),[40]⟩,
  ⟨(2318,2323),[12]⟩,
  ⟨(2318,2327),[15]⟩,
  ⟨(2320,2321),[30]⟩,
  ⟨(2321,2329),[25]⟩,
  ⟨(2608,2644),[50]⟩,
  ⟨(2611,2637),[48]⟩,
  ⟨(2613,2631),[34]⟩,
  ⟨(2614,2632),[49]⟩,
  ⟨(2614,2641),[24]⟩,
  ⟨(2616,2635),[38]⟩,
  ⟨(2620,2637),[44]⟩,
  ⟨(2621,2631),[20]⟩,
  ⟨(2628,2631),[46]⟩,
  ⟨(2629,2630),[45]⟩,
  ⟨(2889,2906),[11]⟩,
  ⟨(2894,2903),[13]⟩,
  ⟨(2895,2901),[39]⟩,
  ⟨(2898,2901),[16]⟩,
  ⟨(2899,2904),[51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1596
