module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R386
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 285), (271, 267), (284, 285), (319, 318), (327, 326), (323, 319), (319, 316), (312, 312), (231, 229), (296, 297), (340, 340), (336, 338)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1154,1158),[26]⟩,
  ⟨(1168,1174),[3]⟩,
  ⟨(1211,1213),[8]⟩,
  ⟨(1218,1219),[1]⟩,
  ⟨(1433,1434),[7]⟩,
  ⟨(1492,1497),[18]⟩,
  ⟨(1501,1506),[14]⟩,
  ⟨(1538,1542),[25]⟩,
  ⟨(1546,1550),[2]⟩,
  ⟨(1547,1550),[0]⟩,
  ⟨(1610,1614),[6]⟩,
  ⟨(1615,1621),[16]⟩,
  ⟨(1728,1740),[22]⟩,
  ⟨(1777,1778),[10]⟩,
  ⟨(1851,1852),[5]⟩,
  ⟨(1907,1909),[19]⟩,
  ⟨(2031,2040),[11]⟩,
  ⟨(2067,2072),[27]⟩,
  ⟨(2068,2070),[28]⟩,
  ⟨(2076,2081),[23]⟩,
  ⟨(2081,2091),[9]⟩,
  ⟨(2145,2149),[20]⟩,
  ⟨(2145,2155),[12]⟩,
  ⟨(2148,2153),[4]⟩,
  ⟨(2410,2411),[13]⟩,
  ⟨(2412,2417),[24]⟩,
  ⟨(2473,2474),[21]⟩,
  ⟨(2481,2491),[15]⟩,
  ⟨(2513,2514),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R386
