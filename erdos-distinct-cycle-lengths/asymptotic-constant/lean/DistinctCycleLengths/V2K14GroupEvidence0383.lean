module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R383
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (306, 304), (306, 307), (346, 347), (302, 303), (312, 313), (270, 268), (320, 322), (304, 302), (302, 300), (278, 277), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1205,1206),[22]⟩,
  ⟨(1212,1214),[0]⟩,
  ⟨(1224,1226),[3]⟩,
  ⟨(1229,1230),[9]⟩,
  ⟨(1416,1420),[2]⟩,
  ⟨(1418,1422),[6]⟩,
  ⟨(1461,1464),[28]⟩,
  ⟨(1496,1500),[1]⟩,
  ⟨(1530,1532),[19]⟩,
  ⟨(1565,1570),[7]⟩,
  ⟨(1618,1620),[18]⟩,
  ⟨(1628,1630),[14]⟩,
  ⟨(1803,1808),[25]⟩,
  ⟨(1824,1826),[4]⟩,
  ⟨(1828,1830),[16]⟩,
  ⟨(1837,1838),[10]⟩,
  ⟨(2085,2086),[24]⟩,
  ⟨(2091,2094),[8]⟩,
  ⟨(2093,2096),[12]⟩,
  ⟨(2112,2114),[5]⟩,
  ⟨(2152,2156),[15]⟩,
  ⟨(2155,2156),[27]⟩,
  ⟨(2165,2166),[23]⟩,
  ⟨(2181,2184),[11]⟩,
  ⟨(2403,2408),[26]⟩,
  ⟨(2422,2426),[21]⟩,
  ⟨(2428,2430),[20]⟩,
  ⟨(2436,2438),[17]⟩,
  ⟨(2447,2452),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R383
