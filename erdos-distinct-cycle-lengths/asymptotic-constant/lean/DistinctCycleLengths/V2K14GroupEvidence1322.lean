module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1322
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (307, 307), (303, 304), (343, 344), (299, 300), (310, 311), (271, 271), (317, 318), (306, 306), (291, 291), (260, 260), (290, 290)]
def word : Nat → Nat := fun i => (masks0_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1172),[0]⟩,
  ⟨(1204,1206),[22]⟩,
  ⟨(1206,1208),[1]⟩,
  ⟨(1250,1253),[19]⟩,
  ⟨(1422,1423),[6]⟩,
  ⟨(1464,1465),[28]⟩,
  ⟨(1471,1473),[5]⟩,
  ⟨(1498,1500),[10]⟩,
  ⟨(1551,1553),[3]⟩,
  ⟨(1571,1572),[7]⟩,
  ⟨(1586,1588),[8]⟩,
  ⟨(1621,1624),[15]⟩,
  ⟨(1771,1772),[2]⟩,
  ⟨(1820,1823),[11]⟩,
  ⟨(1833,1836),[23]⟩,
  ⟨(1858,1861),[20]⟩,
  ⟨(2055,2057),[27]⟩,
  ⟨(2089,2092),[9]⟩,
  ⟨(2090,2094),[18]⟩,
  ⟨(2108,2111),[4]⟩,
  ⟨(2135,2137),[25]⟩,
  ⟨(2139,2144),[17]⟩,
  ⟨(2150,2153),[26]⟩,
  ⟨(2178,2182),[16]⟩,
  ⟨(2423,2425),[21]⟩,
  ⟨(2428,2431),[13]⟩,
  ⟨(2433,2436),[24]⟩,
  ⟨(2449,2453),[12]⟩,
  ⟨(2451,2453),[14]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1322
