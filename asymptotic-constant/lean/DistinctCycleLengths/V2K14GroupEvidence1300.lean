module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1300
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (306, 303), (306, 309), (346, 349), (302, 305), (312, 314), (260, 260), (320, 324), (304, 300), (302, 299), (270, 267), (278, 277)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1183,1186),[26]⟩,
  ⟨(1219,1222),[1]⟩,
  ⟨(1225,1226),[3]⟩,
  ⟨(1230,1231),[8]⟩,
  ⟨(1416,1420),[2]⟩,
  ⟨(1417,1422),[6]⟩,
  ⟨(1482,1484),[25]⟩,
  ⟨(1490,1495),[0]⟩,
  ⟨(1550,1559),[16]⟩,
  ⟨(1560,1562),[7]⟩,
  ⟨(1618,1625),[18]⟩,
  ⟨(1628,1634),[14]⟩,
  ⟨(1808,1810),[22]⟩,
  ⟨(1808,1814),[19]⟩,
  ⟨(1836,1838),[5]⟩,
  ⟨(1840,1848),[10]⟩,
  ⟨(2079,2086),[28]⟩,
  ⟨(2093,2094),[9]⟩,
  ⟨(2094,2096),[12]⟩,
  ⟨(2102,2104),[4]⟩,
  ⟨(2152,2156),[20]⟩,
  ⟨(2156,2158),[27]⟩,
  ⟨(2166,2167),[23]⟩,
  ⟨(2169,2174),[11]⟩,
  ⟨(2418,2423),[24]⟩,
  ⟨(2423,2426),[21]⟩,
  ⟨(2430,2441),[15]⟩,
  ⟨(2436,2444),[17]⟩,
  ⟨(2459,2462),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1300
