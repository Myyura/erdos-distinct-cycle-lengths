module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1586
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 309), (349, 351), (261, 260), (341, 339), (317, 315), (284, 285), (286, 284), (277, 276), (302, 302), (290, 291), (305, 303), (297, 297)]
def word : Nat → Nat := fun i => (masks0_44[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1147,1149),[22]⟩,
  ⟨(1192,1193),[0]⟩,
  ⟨(1211,1215),[1]⟩,
  ⟨(1221,1225),[19]⟩,
  ⟨(1460,1462),[6]⟩,
  ⟨(1469,1471),[28]⟩,
  ⟨(1483,1485),[8]⟩,
  ⟨(1489,1490),[5]⟩,
  ⟨(1535,1536),[15]⟩,
  ⟨(1556,1562),[10]⟩,
  ⟨(1561,1562),[7]⟩,
  ⟨(1572,1575),[3]⟩,
  ⟨(1754,1758),[20]⟩,
  ⟨(1770,1771),[23]⟩,
  ⟨(1816,1820),[11]⟩,
  ⟨(1883,1886),[2]⟩,
  ⟨(2026,2030),[16]⟩,
  ⟨(2065,2067),[4]⟩,
  ⟨(2067,2070),[27]⟩,
  ⟨(2074,2076),[26]⟩,
  ⟨(2099,2107),[18]⟩,
  ⟨(2129,2134),[17]⟩,
  ⟨(2152,2153),[25]⟩,
  ⟨(2154,2161),[9]⟩,
  ⟨(2349,2353),[13]⟩,
  ⟨(2426,2429),[21]⟩,
  ⟨(2440,2441),[12]⟩,
  ⟨(2452,2453),[14]⟩,
  ⟨(2462,2463),[24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1586
