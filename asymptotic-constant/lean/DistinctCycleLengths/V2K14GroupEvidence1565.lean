module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1565
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 303), (309, 311), (314, 307), (307, 307), (313, 309), (307, 310), (306, 313), (306, 296), (311, 306), (311, 299), (305, 315), (306, 300)]
def word : Nat → Nat := fun i => (masks0_58[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1211,1235),[26]⟩,
  ⟨(1217,1225),[15]⟩,
  ⟨(1219,1236),[0]⟩,
  ⟨(1227,1228),[6]⟩,
  ⟨(1533,1546),[22]⟩,
  ⟨(1535,1543),[8]⟩,
  ⟨(1536,1541),[7]⟩,
  ⟨(1536,1547),[13]⟩,
  ⟨(1537,1538),[17]⟩,
  ⟨(1537,1548),[1]⟩,
  ⟨(1540,1547),[3]⟩,
  ⟨(1541,1543),[2]⟩,
  ⟨(1830,1855),[16]⟩,
  ⟨(1836,1848),[11]⟩,
  ⟨(1840,1841),[25]⟩,
  ⟨(1846,1852),[5]⟩,
  ⟨(2134,2156),[20]⟩,
  ⟨(2134,2162),[28]⟩,
  ⟨(2135,2154),[19]⟩,
  ⟨(2137,2157),[14]⟩,
  ⟨(2138,2148),[18]⟩,
  ⟨(2138,2154),[23]⟩,
  ⟨(2139,2158),[27]⟩,
  ⟨(2145,2155),[4]⟩,
  ⟨(2449,2478),[12]⟩,
  ⟨(2454,2465),[10]⟩,
  ⟨(2457,2471),[21]⟩,
  ⟨(2459,2465),[24]⟩,
  ⟨(2472,2478),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1565
