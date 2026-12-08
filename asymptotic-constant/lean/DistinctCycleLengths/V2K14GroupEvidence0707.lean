module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R707
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(335, 331), (294, 298), (301, 304), (311, 312), (255, 254), (320, 317), (217, 218), (333, 332), (356, 353), (261, 263), (255, 252), (259, 258)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1119,1125),[16]⟩,
  ⟨(1137,1139),[7]⟩,
  ⟨(1147,1150),[0]⟩,
  ⟨(1176,1182),[3]⟩,
  ⟨(1193,1195),[1]⟩,
  ⟨(1206,1209),[26]⟩,
  ⟨(1636,1637),[18]⟩,
  ⟨(1656,1661),[6]⟩,
  ⟨(1661,1667),[19]⟩,
  ⟨(1661,1668),[13]⟩,
  ⟨(1675,1678),[2]⟩,
  ⟨(1682,1683),[10]⟩,
  ⟨(1706,1712),[9]⟩,
  ⟨(1721,1724),[4]⟩,
  ⟨(1758,1760),[17]⟩,
  ⟨(1776,1779),[8]⟩,
  ⟨(1779,1783),[5]⟩,
  ⟨(1808,1810),[14]⟩,
  ⟨(1820,1830),[23]⟩,
  ⟨(1837,1841),[25]⟩,
  ⟨(1862,1863),[22]⟩,
  ⟨(1885,1893),[21]⟩,
  ⟨(2206,2209),[20]⟩,
  ⟨(2290,2293),[15]⟩,
  ⟨(2292,2300),[12]⟩,
  ⟨(2350,2353),[11]⟩,
  ⟨(2366,2368),[27]⟩,
  ⟨(2459,2470),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R707
