module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1272
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 282), (298, 299), (317, 317), (297, 297), (322, 323), (296, 296), (314, 315), (306, 307), (314, 315), (306, 307), (331, 331), (316, 316)]
def word : Nat → Nat := fun i => (masks0_75[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1225,1227),[7]⟩,
  ⟨(1233,1235),[1]⟩,
  ⟨(1240,1244),[26]⟩,
  ⟨(1241,1243),[4]⟩,
  ⟨(1479,1481),[14]⟩,
  ⟨(1516,1518),[3, 22]⟩,
  ⟨(1551,1553),[0]⟩,
  ⟨(1552,1554),[16]⟩,
  ⟨(1555,1557),[21]⟩,
  ⟨(1571,1573),[10]⟩,
  ⟨(1576,1578),[2]⟩,
  ⟨(1830,1832),[6]⟩,
  ⟨(1837,1841),[18]⟩,
  ⟨(1862,1864),[9]⟩,
  ⟨(1869,1873),[23]⟩,
  ⟨(2107,2111),[11]⟩,
  ⟨(2126,2130),[19]⟩,
  ⟨(2142,2146),[8]⟩,
  ⟨(2163,2167),[27]⟩,
  ⟨(2180,2184),[12]⟩,
  ⟨(2185,2189),[5, 24]⟩,
  ⟨(2188,2192),[28]⟩,
  ⟨(2458,2462),[25]⟩,
  ⟨(2459,2461),[13, 17]⟩,
  ⟨(2466,2470),[15]⟩,
  ⟨(2474,2478),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1272
