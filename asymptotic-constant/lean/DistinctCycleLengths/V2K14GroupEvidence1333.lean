module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1333
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 289), (282, 282), (281, 288), (283, 287), (285, 279), (281, 283), (304, 292), (268, 279), (305, 309), (279, 281), (293, 288), (288, 288)]
def word : Nat → Nat := fun i => (masks0_87[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1130,1137),[14]⟩,
  ⟨(1137,1141),[1]⟩,
  ⟨(1139,1151),[3]⟩,
  ⟨(1141,1142),[15]⟩,
  ⟨(1165,1166),[13]⟩,
  ⟨(1165,1168),[6]⟩,
  ⟨(1684,1697),[19]⟩,
  ⟨(1702,1712),[4]⟩,
  ⟨(1702,1715),[18]⟩,
  ⟨(1703,1714),[16]⟩,
  ⟨(1704,1724),[22]⟩,
  ⟨(1713,1723),[5]⟩,
  ⟨(1715,1725),[23]⟩,
  ⟨(1716,1717),[17]⟩,
  ⟨(1716,1731),[11]⟩,
  ⟨(1719,1731),[25]⟩,
  ⟨(1721,1735),[0]⟩,
  ⟨(1730,1732),[27]⟩,
  ⟨(1730,1743),[8]⟩,
  ⟨(1732,1746),[2]⟩,
  ⟨(1743,1758),[9]⟩,
  ⟨(1746,1749),[10]⟩,
  ⟨(2259,2272),[21]⟩,
  ⟨(2279,2288),[20]⟩,
  ⟨(2282,2304),[26]⟩,
  ⟨(2306,2322),[24]⟩,
  ⟨(2308,2309),[7]⟩,
  ⟨(2311,2324),[12]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1333
