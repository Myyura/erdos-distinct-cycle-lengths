module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R560
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 293), (288, 290), (286, 289), (290, 292), (284, 287), (288, 290), (303, 301), (282, 284), (290, 292), (291, 292), (298, 295), (293, 292)]
def word : Nat → Nat := fun i => (masks0_87[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1150,1159),[14]⟩,
  ⟨(1150,1161),[6]⟩,
  ⟨(1160,1164),[1]⟩,
  ⟨(1166,1167),[15]⟩,
  ⟨(1168,1172),[3]⟩,
  ⟨(1171,1172),[13]⟩,
  ⟨(1720,1734),[22]⟩,
  ⟨(1728,1737),[19]⟩,
  ⟨(1732,1740),[23]⟩,
  ⟨(1734,1743),[16]⟩,
  ⟨(1734,1744),[4]⟩,
  ⟨(1736,1745),[11]⟩,
  ⟨(1738,1747),[8, 18]⟩,
  ⟨(1740,1748),[25]⟩,
  ⟨(1742,1748),[5]⟩,
  ⟨(1750,1751),[17]⟩,
  ⟨(1750,1759),[10]⟩,
  ⟨(1752,1754),[27]⟩,
  ⟨(1752,1758),[0]⟩,
  ⟨(1758,1759),[9]⟩,
  ⟨(1760,1762),[2]⟩,
  ⟨(2310,2324),[26]⟩,
  ⟨(2312,2321),[21]⟩,
  ⟨(2322,2331),[20]⟩,
  ⟨(2322,2333),[7]⟩,
  ⟨(2328,2334),[24]⟩,
  ⟨(2338,2345),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R560
