module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1476
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 302), (349, 343), (313, 307), (294, 299), (247, 251), (274, 280), (328, 328), (291, 299), (251, 256), (276, 273), (306, 303), (287, 292)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1147,1155),[20]⟩,
  ⟨(1157,1175),[22]⟩,
  ⟨(1169,1175),[3]⟩,
  ⟨(1175,1181),[1]⟩,
  ⟨(1186,1187),[7]⟩,
  ⟨(1197,1200),[0]⟩,
  ⟨(1629,1651),[11]⟩,
  ⟨(1664,1669),[10]⟩,
  ⟨(1676,1700),[24]⟩,
  ⟨(1710,1730),[18]⟩,
  ⟨(1711,1718),[23]⟩,
  ⟨(1722,1732),[13]⟩,
  ⟨(1758,1772),[8]⟩,
  ⟨(1765,1766),[4]⟩,
  ⟨(1770,1778),[16]⟩,
  ⟨(1780,1791),[21]⟩,
  ⟨(1781,1786),[26]⟩,
  ⟨(1783,1784),[2]⟩,
  ⟨(1839,1851),[14]⟩,
  ⟨(1842,1849),[15]⟩,
  ⟨(1846,1859),[6]⟩,
  ⟨(1848,1856),[5]⟩,
  ⟨(2319,2332),[19]⟩,
  ⟨(2345,2348),[12]⟩,
  ⟨(2345,2355),[9]⟩,
  ⟨(2349,2356),[25]⟩,
  ⟨(2357,2367),[27]⟩,
  ⟨(2361,2374),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1476
