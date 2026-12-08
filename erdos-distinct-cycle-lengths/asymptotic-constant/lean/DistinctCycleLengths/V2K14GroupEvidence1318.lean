module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1318
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(310, 310), (307, 310), (305, 302), (297, 294), (283, 279), (296, 302), (313, 317), (232, 236), (296, 298), (324, 325), (243, 248), (291, 294)]
def word : Nat → Nat := fun i => (masks0_92[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1142,1144),[14]⟩,
  ⟨(1143,1147),[1]⟩,
  ⟨(1159,1173),[12]⟩,
  ⟨(1160,1172),[19]⟩,
  ⟨(1188,1189),[7]⟩,
  ⟨(1199,1208),[0]⟩,
  ⟨(1642,1653),[17]⟩,
  ⟨(1667,1669),[16]⟩,
  ⟨(1671,1695),[24]⟩,
  ⟨(1696,1711),[23]⟩,
  ⟨(1723,1726),[26]⟩,
  ⟨(1728,1735),[2]⟩,
  ⟨(1733,1746),[15]⟩,
  ⟨(1739,1742),[21]⟩,
  ⟨(1756,1765),[5]⟩,
  ⟨(1766,1777),[8, 13]⟩,
  ⟨(1777,1792),[18]⟩,
  ⟨(1808,1809),[11]⟩,
  ⟨(1816,1824),[10]⟩,
  ⟨(1840,1842),[4]⟩,
  ⟨(1847,1858),[3]⟩,
  ⟨(2300,2315),[27]⟩,
  ⟨(2306,2319),[20]⟩,
  ⟨(2328,2346),[22]⟩,
  ⟨(2340,2346),[25]⟩,
  ⟨(2351,2365),[9]⟩,
  ⟨(2363,2369),[6]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1318
