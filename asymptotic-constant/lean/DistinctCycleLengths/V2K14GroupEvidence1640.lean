module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1640
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(330, 329), (329, 329), (303, 305), (269, 270), (267, 265), (269, 274), (335, 331), (308, 298), (256, 236), (331, 331), (328, 328), (335, 331)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1195),[8]⟩,
  ⟨(1194,1199),[2]⟩,
  ⟨(1206,1209),[14]⟩,
  ⟨(1233,1235),[3]⟩,
  ⟨(1400,1431),[25]⟩,
  ⟨(1433,1451),[7]⟩,
  ⟨(1433,1464),[21]⟩,
  ⟨(1524,1558),[28]⟩,
  ⟨(1562,1571),[19]⟩,
  ⟨(1585,1596),[0]⟩,
  ⟨(1587,1591),[1]⟩,
  ⟨(1624,1626),[5]⟩,
  ⟨(1704,1724),[9]⟩,
  ⟨(1830,1866),[22]⟩,
  ⟨(1831,1836),[17]⟩,
  ⟨(1889,1894),[6]⟩,
  ⟨(2010,2024),[11]⟩,
  ⟨(2097,2116),[10]⟩,
  ⟨(2097,2129),[24]⟩,
  ⟨(2100,2114),[18]⟩,
  ⟨(2133,2147),[15]⟩,
  ⟨(2134,2151),[13]⟩,
  ⟨(2135,2142),[16]⟩,
  ⟨(2162,2169),[4]⟩,
  ⟨(2362,2395),[23]⟩,
  ⟨(2399,2419),[12]⟩,
  ⟨(2447,2484),[27]⟩,
  ⟨(2455,2493),[26]⟩,
  ⟨(2485,2497),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1640
