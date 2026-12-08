module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1474
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(285, 285), (313, 320), (310, 310), (279, 275), (288, 286), (313, 314), (326, 326), (320, 318), (311, 310), (263, 264), (317, 318), (366, 362)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1199,1208),[3]⟩,
  ⟨(1203,1209),[1]⟩,
  ⟨(1218,1220),[26]⟩,
  ⟨(1233,1244),[8]⟩,
  ⟨(1452,1457),[18]⟩,
  ⟨(1506,1511),[7]⟩,
  ⟨(1510,1512),[14]⟩,
  ⟨(1511,1517),[16]⟩,
  ⟨(1569,1575),[0]⟩,
  ⟨(1584,1585),[6]⟩,
  ⟨(1622,1627),[25]⟩,
  ⟨(1632,1636),[2]⟩,
  ⟨(1776,1777),[5]⟩,
  ⟨(1831,1842),[19]⟩,
  ⟨(1870,1871),[10]⟩,
  ⟨(1893,1898),[22]⟩,
  ⟨(2090,2091),[20]⟩,
  ⟨(2090,2094),[11]⟩,
  ⟨(2093,2097),[12]⟩,
  ⟨(2135,2143),[27]⟩,
  ⟨(2144,2145),[9]⟩,
  ⟨(2154,2157),[4]⟩,
  ⟨(2195,2196),[23]⟩,
  ⟨(2200,2202),[28]⟩,
  ⟨(2438,2444),[13]⟩,
  ⟨(2467,2470),[24]⟩,
  ⟨(2468,2469),[21]⟩,
  ⟨(2508,2516),[17]⟩,
  ⟨(2511,2515),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1474
