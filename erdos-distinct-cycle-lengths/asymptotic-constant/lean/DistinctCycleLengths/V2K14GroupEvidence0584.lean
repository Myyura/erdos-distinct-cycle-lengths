module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R584
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 306), (343, 342), (307, 307), (302, 306), (252, 252), (280, 276), (329, 330), (298, 302), (252, 255), (279, 276), (308, 307), (288, 290)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1161,1165),[20]⟩,
  ⟨(1167,1177),[22]⟩,
  ⟨(1176,1177),[3]⟩,
  ⟨(1180,1182),[7]⟩,
  ⟨(1191,1195),[1]⟩,
  ⟨(1200,1209),[0]⟩,
  ⟨(1653,1655),[11]⟩,
  ⟨(1672,1673),[10]⟩,
  ⟨(1700,1712),[24]⟩,
  ⟨(1720,1729),[23]⟩,
  ⟨(1734,1736),[13]⟩,
  ⟨(1740,1742),[18]⟩,
  ⟨(1768,1775),[8]⟩,
  ⟨(1771,1773),[4]⟩,
  ⟨(1784,1785),[16]⟩,
  ⟨(1787,1789),[26]⟩,
  ⟨(1787,1792),[2]⟩,
  ⟨(1791,1806),[21]⟩,
  ⟨(1845,1847),[15]⟩,
  ⟨(1852,1854),[6]⟩,
  ⟨(1855,1862),[14]⟩,
  ⟨(1864,1867),[5]⟩,
  ⟨(2336,2339),[19]⟩,
  ⟨(2355,2358),[9]⟩,
  ⟨(2360,2363),[12]⟩,
  ⟨(2362,2370),[25]⟩,
  ⟨(2373,2384),[27]⟩,
  ⟨(2378,2382),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R584
