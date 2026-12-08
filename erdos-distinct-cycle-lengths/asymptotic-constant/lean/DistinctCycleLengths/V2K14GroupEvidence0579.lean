module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R579
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 282), (311, 310), (240, 240), (347, 350), (268, 272), (328, 332), (311, 313), (263, 261), (300, 304), (356, 352), (287, 285), (296, 296)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1166,1168),[0]⟩,
  ⟨(1170,1174),[22]⟩,
  ⟨(1179,1186),[7]⟩,
  ⟨(1213,1220),[1]⟩,
  ⟨(1216,1218),[3]⟩,
  ⟨(1230,1234),[20]⟩,
  ⟨(1641,1644),[23]⟩,
  ⟨(1685,1688),[2]⟩,
  ⟨(1740,1742),[16]⟩,
  ⟨(1744,1750),[21]⟩,
  ⟨(1749,1752),[15]⟩,
  ⟨(1752,1757),[26]⟩,
  ⟨(1761,1768),[24]⟩,
  ⟨(1775,1782),[10]⟩,
  ⟨(1796,1801),[6]⟩,
  ⟨(1818,1820),[4]⟩,
  ⟨(1843,1848),[14]⟩,
  ⟨(1865,1874),[8]⟩,
  ⟨(1873,1880),[18]⟩,
  ⟨(1878,1882),[13]⟩,
  ⟨(1892,1895),[5]⟩,
  ⟨(1895,1906),[11]⟩,
  ⟨(2340,2346),[17]⟩,
  ⟨(2345,2348),[19]⟩,
  ⟨(2384,2394),[9]⟩,
  ⟨(2396,2402),[25]⟩,
  ⟨(2440,2443),[27]⟩,
  ⟨(2452,2458),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R579
