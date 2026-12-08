module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R842
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 302), (338, 343), (302, 307), (295, 300), (248, 252), (277, 281), (323, 328), (291, 296), (246, 250), (275, 279), (303, 308), (283, 287)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1143,1161),[22]⟩,
  ⟨(1146,1164),[20]⟩,
  ⟨(1158,1176),[3]⟩,
  ⟨(1163,1181),[7]⟩,
  ⟨(1169,1188),[1]⟩,
  ⟨(1177,1196),[0]⟩,
  ⟨(1624,1649),[11]⟩,
  ⟨(1645,1671),[10]⟩,
  ⟨(1666,1693),[24]⟩,
  ⟨(1687,1715),[23]⟩,
  ⟨(1707,1733),[13]⟩,
  ⟨(1709,1736),[18]⟩,
  ⟨(1736,1763),[8]⟩,
  ⟨(1741,1768),[4]⟩,
  ⟨(1754,1782),[16]⟩,
  ⟨(1754,1783),[21]⟩,
  ⟨(1755,1783),[26]⟩,
  ⟨(1756,1784),[2]⟩,
  ⟨(1814,1842),[15]⟩,
  ⟨(1821,1850),[14]⟩,
  ⟨(1824,1852),[6]⟩,
  ⟨(1831,1860),[5]⟩,
  ⟨(2296,2332),[19]⟩,
  ⟨(2315,2351),[9]⟩,
  ⟨(2318,2355),[12, 25]⟩,
  ⟨(2328,2365),[27]⟩,
  ⟨(2337,2374),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R842
