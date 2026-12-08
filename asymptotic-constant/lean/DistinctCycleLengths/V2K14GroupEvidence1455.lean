module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1455
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 288), (337, 326), (306, 313), (250, 256), (299, 288), (301, 285), (293, 291), (304, 314), (299, 279), (240, 254), (354, 341), (295, 280)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1154,1188),[13]⟩,
  ⟨(1169,1197),[22]⟩,
  ⟨(1169,1205),[0]⟩,
  ⟨(1176,1196),[1]⟩,
  ⟨(1178,1184),[3]⟩,
  ⟨(1184,1196),[14]⟩,
  ⟨(1648,1676),[11]⟩,
  ⟨(1677,1689),[19]⟩,
  ⟨(1681,1693),[10]⟩,
  ⟨(1706,1710),[18]⟩,
  ⟨(1721,1777),[4]⟩,
  ⟨(1725,1785),[6]⟩,
  ⟨(1763,1803),[12]⟩,
  ⟨(1763,1807),[23]⟩,
  ⟨(1765,1787),[21]⟩,
  ⟨(1769,1803),[2]⟩,
  ⟨(1777,1779),[25]⟩,
  ⟨(1777,1791),[15]⟩,
  ⟨(1807,1895),[8]⟩,
  ⟨(1824,1892),[9]⟩,
  ⟨(1848,1892),[16]⟩,
  ⟨(1865,1889),[17]⟩,
  ⟨(2318,2380),[7]⟩,
  ⟨(2320,2372),[26]⟩,
  ⟨(2321,2375),[5]⟩,
  ⟨(2356,2414),[24]⟩,
  ⟨(2371,2389),[27]⟩,
  ⟨(2374,2402),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1455
