module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1312
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 282), (298, 318), (286, 286), (266, 266), (310, 287), (327, 327), (324, 305), (306, 307), (290, 291), (306, 307), (331, 331), (347, 347)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1191,1213),[8]⟩,
  ⟨(1210,1226),[26]⟩,
  ⟨(1217,1238),[3]⟩,
  ⟨(1218,1221),[1]⟩,
  ⟨(1430,1448),[7]⟩,
  ⟨(1446,1448),[18]⟩,
  ⟨(1479,1500),[14]⟩,
  ⟨(1507,1549),[0]⟩,
  ⟨(1518,1540),[16]⟩,
  ⟨(1586,1587),[2]⟩,
  ⟨(1601,1603),[25]⟩,
  ⟨(1617,1635),[6]⟩,
  ⟨(1814,1835),[10]⟩,
  ⟨(1819,1859),[19]⟩,
  ⟨(1820,1842),[5]⟩,
  ⟨(1831,1834),[22]⟩,
  ⟨(2084,2105),[9]⟩,
  ⟨(2093,2096),[11]⟩,
  ⟨(2102,2103),[20]⟩,
  ⟨(2107,2127),[27]⟩,
  ⟨(2114,2154),[12]⟩,
  ⟨(2159,2160),[23]⟩,
  ⟨(2164,2187),[28]⟩,
  ⟨(2173,2194),[4]⟩,
  ⟨(2416,2456),[24]⟩,
  ⟨(2435,2437),[13]⟩,
  ⟨(2443,2464),[15]⟩,
  ⟨(2451,2469),[17]⟩,
  ⟨(2460,2463),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1312
