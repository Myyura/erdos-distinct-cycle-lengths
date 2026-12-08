module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1344
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(350, 352), (291, 293), (301, 299), (267, 266), (307, 306), (326, 327), (283, 282), (316, 315), (299, 301), (322, 324), (287, 286), (275, 275)]
def word : Nat → Nat := fun i => (masks0_44[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1149,1150),[0]⟩,
  ⟨(1203,1205),[1]⟩,
  ⟨(1211,1212),[19]⟩,
  ⟨(1224,1225),[22]⟩,
  ⟨(1434,1435),[10]⟩,
  ⟨(1493,1494),[6]⟩,
  ⟨(1499,1501),[28]⟩,
  ⟨(1527,1529),[5]⟩,
  ⟨(1530,1534),[7]⟩,
  ⟨(1532,1533),[8]⟩,
  ⟨(1556,1562),[3]⟩,
  ⟨(1590,1593),[15]⟩,
  ⟨(1753,1754),[2]⟩,
  ⟨(1804,1806),[11]⟩,
  ⟨(1808,1810),[23]⟩,
  ⟨(1882,1883),[20]⟩,
  ⟨(2033,2035),[9]⟩,
  ⟨(2057,2061),[18]⟩,
  ⟨(2092,2095),[17]⟩,
  ⟨(2099,2100),[27]⟩,
  ⟨(2124,2125),[4]⟩,
  ⟨(2128,2133),[25]⟩,
  ⟨(2130,2132),[26]⟩,
  ⟨(2156,2158),[16]⟩,
  ⟨(2388,2391),[12]⟩,
  ⟨(2411,2415),[24]⟩,
  ⟨(2431,2433),[21]⟩,
  ⟨(2457,2464),[14]⟩,
  ⟨(2475,2477),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1344
