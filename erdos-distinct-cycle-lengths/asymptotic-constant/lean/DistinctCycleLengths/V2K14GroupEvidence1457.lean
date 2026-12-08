module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1457
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(346, 342), (315, 304), (301, 308), (342, 350), (297, 304), (312, 314), (262, 262), (313, 322), (318, 305), (312, 300), (279, 268), (283, 280)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1205),[26]⟩,
  ⟨(1218,1237),[1]⟩,
  ⟨(1226,1240),[3]⟩,
  ⟨(1239,1240),[8]⟩,
  ⟨(1422,1440),[2]⟩,
  ⟨(1424,1448),[6]⟩,
  ⟨(1489,1496),[0]⟩,
  ⟨(1489,1505),[25]⟩,
  ⟨(1543,1558),[16]⟩,
  ⟨(1567,1569),[7]⟩,
  ⟨(1614,1622),[18]⟩,
  ⟨(1628,1632),[14]⟩,
  ⟨(1809,1818),[19]⟩,
  ⟨(1815,1821),[22]⟩,
  ⟨(1836,1847),[5]⟩,
  ⟨(1849,1883),[10]⟩,
  ⟨(2087,2121),[28]⟩,
  ⟨(2101,2114),[9]⟩,
  ⟨(2103,2122),[12]⟩,
  ⟨(2106,2127),[4]⟩,
  ⟨(2156,2159),[20]⟩,
  ⟨(2161,2170),[27]⟩,
  ⟨(2171,2184),[23]⟩,
  ⟨(2177,2207),[11]⟩,
  ⟨(2425,2428),[24]⟩,
  ⟨(2425,2444),[15]⟩,
  ⟨(2428,2452),[21]⟩,
  ⟨(2438,2446),[17]⟩,
  ⟨(2467,2493),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1457
