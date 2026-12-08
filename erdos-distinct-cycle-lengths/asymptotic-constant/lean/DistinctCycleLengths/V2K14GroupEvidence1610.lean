module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1610
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 268), (349, 344), (274, 273), (275, 276), (135, 134), (279, 280), (273, 272), (347, 344), (350, 348), (338, 334), (273, 271), (287, 284)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(953,961),[13]⟩,
  ⟨(956,966),[14]⟩,
  ⟨(1101,1106),[0]⟩,
  ⟨(1107,1112),[2]⟩,
  ⟨(1360,1368),[17]⟩,
  ⟨(1379,1387),[7]⟩,
  ⟨(1518,1527),[12]⟩,
  ⟨(1521,1532),[15]⟩,
  ⟨(1628,1640),[3]⟩,
  ⟨(1636,1648),[5]⟩,
  ⟨(1640,1644),[1]⟩,
  ⟨(1641,1656),[4]⟩,
  ⟨(1645,1653),[23]⟩,
  ⟨(1647,1655),[21]⟩,
  ⟨(1666,1673),[22]⟩,
  ⟨(1904,1916),[19]⟩,
  ⟨(1909,1924),[18]⟩,
  ⟨(1913,1925),[9]⟩,
  ⟨(1923,1934),[20]⟩,
  ⟨(1926,1941),[10]⟩,
  ⟨(1934,1945),[8]⟩,
  ⟨(2051,2059),[11]⟩,
  ⟨(2060,2070),[16]⟩,
  ⟨(2191,2206),[6]⟩,
  ⟨(2194,2209),[24]⟩,
  ⟨(2471,2485),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1610
