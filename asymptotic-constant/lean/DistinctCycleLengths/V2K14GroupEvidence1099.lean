module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1099
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 257), (288, 289), (329, 330), (297, 273), (273, 299), (281, 330), (341, 342), (268, 269), (329, 329), (276, 277), (337, 338), (331, 330)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1226),[3]⟩,
  ⟨(1181,1183),[1]⟩,
  ⟨(1214,1217),[26]⟩,
  ⟨(1230,1231),[8]⟩,
  ⟨(1406,1453),[18]⟩,
  ⟨(1417,1418),[14]⟩,
  ⟨(1456,1509),[16]⟩,
  ⟨(1531,1579),[7]⟩,
  ⟨(1546,1596),[25]⟩,
  ⟨(1557,1558),[0]⟩,
  ⟨(1566,1617),[6]⟩,
  ⟨(1626,1629),[2]⟩,
  ⟨(1779,1831),[5]⟩,
  ⟨(1786,1790),[19]⟩,
  ⟨(1816,1865),[10]⟩,
  ⟨(1836,1889),[22]⟩,
  ⟨(2053,2103),[23]⟩,
  ⟨(2068,2075),[20]⟩,
  ⟨(2073,2124),[4]⟩,
  ⟨(2089,2091),[27]⟩,
  ⟨(2095,2097),[11]⟩,
  ⟨(2134,2188),[12]⟩,
  ⟨(2158,2162),[28]⟩,
  ⟨(2194,2200),[9]⟩,
  ⟨(2375,2421),[21]⟩,
  ⟨(2408,2462),[15]⟩,
  ⟨(2441,2494),[24]⟩,
  ⟨(2463,2464),[13]⟩,
  ⟨(2467,2469),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1099
