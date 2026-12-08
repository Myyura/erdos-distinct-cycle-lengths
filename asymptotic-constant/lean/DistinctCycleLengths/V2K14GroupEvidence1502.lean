module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1502
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 342), (243, 241), (270, 275), (341, 337), (265, 262), (377, 369), (250, 248), (326, 328), (245, 251), (339, 331), (312, 315), (347, 345)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1158,1160),[26]⟩,
  ⟨(1160,1164),[1]⟩,
  ⟨(1195,1198),[8]⟩,
  ⟨(1216,1229),[3]⟩,
  ⟨(1422,1424),[2]⟩,
  ⟨(1450,1453),[7]⟩,
  ⟨(1472,1476),[0]⟩,
  ⟨(1607,1608),[25]⟩,
  ⟨(1608,1625),[6]⟩,
  ⟨(1611,1621),[16]⟩,
  ⟨(1613,1620),[18]⟩,
  ⟨(1617,1631),[14]⟩,
  ⟨(1711,1712),[22]⟩,
  ⟨(1831,1832),[10]⟩,
  ⟨(1851,1868),[19]⟩,
  ⟨(1894,1907),[5]⟩,
  ⟨(1926,1929),[9]⟩,
  ⟨(2082,2086),[28]⟩,
  ⟨(2089,2096),[20]⟩,
  ⟨(2113,2129),[12]⟩,
  ⟨(2119,2139),[11]⟩,
  ⟨(2134,2136),[27]⟩,
  ⟨(2138,2147),[23]⟩,
  ⟨(2138,2165),[4]⟩,
  ⟨(2389,2390),[24]⟩,
  ⟨(2405,2419),[15]⟩,
  ⟨(2487,2502),[21]⟩,
  ⟨(2559,2567),[17]⟩,
  ⟨(2565,2575),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1502
