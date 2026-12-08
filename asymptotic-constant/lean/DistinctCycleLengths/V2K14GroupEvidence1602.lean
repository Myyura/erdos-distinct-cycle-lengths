module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1602
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 282), (311, 275), (303, 287), (310, 277), (280, 312), (304, 290), (284, 306), (277, 272), (273, 288), (291, 309), (280, 306), (287, 272)]
def word : Nat → Nat := fun i => (masks0_90[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1106,1174),[14]⟩,
  ⟨(1131,1175),[13]⟩,
  ⟨(1138,1156),[22]⟩,
  ⟨(1146,1153),[0]⟩,
  ⟨(1158,1198),[1]⟩,
  ⟨(1165,1204),[3]⟩,
  ⟨(1695,1768),[15]⟩,
  ⟨(1703,1784),[12]⟩,
  ⟨(1714,1750),[16]⟩,
  ⟨(1714,1761),[9]⟩,
  ⟨(1718,1758),[6]⟩,
  ⟨(1719,1756),[18]⟩,
  ⟨(1721,1753),[19]⟩,
  ⟨(1721,1769),[11]⟩,
  ⟨(1723,1755),[21]⟩,
  ⟨(1726,1746),[8]⟩,
  ⟨(1728,1734),[23]⟩,
  ⟨(1729,1738),[17]⟩,
  ⟨(1733,1751),[4]⟩,
  ⟨(1735,1748),[25]⟩,
  ⟨(1735,1756),[10]⟩,
  ⟨(1737,1738),[2]⟩,
  ⟨(2268,2313),[24]⟩,
  ⟨(2277,2321),[26]⟩,
  ⟨(2295,2364),[20]⟩,
  ⟨(2307,2352),[7]⟩,
  ⟨(2317,2343),[5]⟩,
  ⟨(2325,2326),[27]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1602
