module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R516
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 296), (271, 270), (309, 306), (290, 289), (303, 304), (305, 309), (351, 354), (263, 262), (296, 299), (287, 288), (328, 331), (346, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1173),[3]⟩,
  ⟨(1197,1201),[1]⟩,
  ⟨(1197,1203),[26]⟩,
  ⟨(1235,1238),[8]⟩,
  ⟨(1424,1426),[14]⟩,
  ⟨(1441,1444),[18]⟩,
  ⟨(1489,1495),[16]⟩,
  ⟨(1538,1547),[25]⟩,
  ⟨(1541,1544),[7]⟩,
  ⟨(1604,1606),[0]⟩,
  ⟨(1605,1607),[2]⟩,
  ⟨(1617,1628),[6]⟩,
  ⟨(1795,1800),[22]⟩,
  ⟨(1826,1831),[10]⟩,
  ⟨(1827,1834),[5]⟩,
  ⟨(1840,1843),[19]⟩,
  ⟨(2050,2051),[20]⟩,
  ⟨(2079,2086),[23]⟩,
  ⟨(2095,2105),[11]⟩,
  ⟨(2099,2101),[27]⟩,
  ⟨(2100,2102),[28]⟩,
  ⟨(2148,2153),[9]⟩,
  ⟨(2158,2167),[4]⟩,
  ⟨(2160,2174),[12]⟩,
  ⟨(2431,2436),[21]⟩,
  ⟨(2438,2440),[15]⟩,
  ⟨(2450,2461),[24]⟩,
  ⟨(2456,2464),[13]⟩,
  ⟨(2487,2493),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R516
