module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R843
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 299), (344, 337), (307, 302), (299, 298), (252, 248), (283, 274), (328, 323), (295, 294), (250, 248), (281, 273), (309, 303), (287, 284)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1144,1168),[20]⟩,
  ⟨(1149,1160),[22]⟩,
  ⟨(1157,1178),[3]⟩,
  ⟨(1161,1184),[7]⟩,
  ⟨(1172,1188),[1]⟩,
  ⟨(1183,1194),[0]⟩,
  ⟨(1625,1652),[11]⟩,
  ⟨(1644,1674),[10]⟩,
  ⟨(1675,1692),[24]⟩,
  ⟨(1694,1714),[23]⟩,
  ⟨(1705,1738),[13]⟩,
  ⟨(1710,1738),[18]⟩,
  ⟨(1740,1764),[8]⟩,
  ⟨(1742,1770),[4]⟩,
  ⟨(1755,1784),[16]⟩,
  ⟨(1757,1786),[26]⟩,
  ⟨(1759,1784),[2]⟩,
  ⟨(1764,1780),[21]⟩,
  ⟨(1814,1844),[15]⟩,
  ⟨(1822,1856),[6]⟩,
  ⟨(1825,1850),[14]⟩,
  ⟨(1833,1862),[5]⟩,
  ⟨(2297,2334),[19]⟩,
  ⟨(2316,2354),[9]⟩,
  ⟨(2320,2358),[12]⟩,
  ⟨(2323,2356),[25]⟩,
  ⟨(2336,2366),[27]⟩,
  ⟨(2340,2376),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R843
