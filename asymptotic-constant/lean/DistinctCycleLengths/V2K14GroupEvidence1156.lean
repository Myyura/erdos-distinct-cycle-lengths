module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1156
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 268), (277, 252), (320, 316), (297, 296), (271, 276), (278, 285), (315, 334), (315, 307), (306, 308), (309, 321), (352, 352), (327, 332)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1184),[3]⟩,
  ⟨(1187,1192),[0]⟩,
  ⟨(1214,1234),[22]⟩,
  ⟨(1226,1232),[9]⟩,
  ⟨(1408,1436),[14]⟩,
  ⟨(1458,1464),[7]⟩,
  ⟨(1482,1484),[1]⟩,
  ⟨(1508,1510),[18]⟩,
  ⟨(1519,1532),[19]⟩,
  ⟨(1581,1624),[6]⟩,
  ⟨(1586,1591),[2]⟩,
  ⟨(1609,1620),[28]⟩,
  ⟨(1731,1734),[4]⟩,
  ⟨(1828,1850),[16]⟩,
  ⟨(1838,1842),[25]⟩,
  ⟨(1871,1872),[10]⟩,
  ⟨(2048,2068),[23]⟩,
  ⟨(2064,2085),[15]⟩,
  ⟨(2094,2128),[11]⟩,
  ⟨(2103,2152),[12]⟩,
  ⟨(2113,2114),[8]⟩,
  ⟨(2114,2152),[5]⟩,
  ⟨(2142,2148),[27]⟩,
  ⟨(2152,2175),[24]⟩,
  ⟨(2389,2398),[26]⟩,
  ⟨(2414,2415),[13]⟩,
  ⟨(2454,2456),[20]⟩,
  ⟨(2461,2462),[21]⟩,
  ⟨(2473,2490),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1156
