module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R595
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (310, 307), (301, 304), (341, 344), (297, 300), (309, 311), (274, 271), (314, 318), (310, 306), (306, 303), (279, 278), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1202,1208),[0]⟩,
  ⟨(1206,1207),[22]⟩,
  ⟨(1225,1226),[3]⟩,
  ⟨(1227,1228),[9]⟩,
  ⟨(1420,1424),[2]⟩,
  ⟨(1423,1428),[6]⟩,
  ⟨(1465,1469),[28]⟩,
  ⟨(1500,1504),[1]⟩,
  ⟨(1518,1525),[19]⟩,
  ⟨(1572,1579),[7]⟩,
  ⟨(1606,1613),[18]⟩,
  ⟨(1618,1624),[14]⟩,
  ⟨(1809,1815),[25]⟩,
  ⟨(1814,1822),[16]⟩,
  ⟨(1825,1826),[4]⟩,
  ⟨(1835,1836),[10]⟩,
  ⟨(2083,2084),[24]⟩,
  ⟨(2092,2093),[8]⟩,
  ⟨(2095,2097),[12]⟩,
  ⟨(2110,2111),[5]⟩,
  ⟨(2132,2144),[15]⟩,
  ⟨(2151,2153),[27]⟩,
  ⟨(2163,2164),[23]⟩,
  ⟨(2183,2185),[11]⟩,
  ⟨(2409,2415),[26]⟩,
  ⟨(2422,2425),[20]⟩,
  ⟨(2422,2430),[17]⟩,
  ⟨(2425,2428),[21]⟩,
  ⟨(2453,2459),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R595
