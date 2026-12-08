module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1350
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 299), (270, 266), (319, 315), (284, 280), (310, 306), (298, 282), (330, 326), (306, 302), (268, 264), (305, 324), (318, 338), (363, 358)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1187,1192),[3]⟩,
  ⟨(1201,1209),[1]⟩,
  ⟨(1208,1225),[8]⟩,
  ⟨(1209,1216),[26]⟩,
  ⟨(1429,1461),[14]⟩,
  ⟨(1484,1504),[7]⟩,
  ⟨(1508,1516),[16]⟩,
  ⟨(1517,1520),[18]⟩,
  ⟨(1544,1553),[25]⟩,
  ⟨(1600,1603),[2]⟩,
  ⟨(1604,1625),[0]⟩,
  ⟨(1614,1628),[6]⟩,
  ⟨(1755,1791),[22]⟩,
  ⟨(1805,1806),[10]⟩,
  ⟨(1853,1864),[5]⟩,
  ⟨(1896,1898),[19]⟩,
  ⟨(2041,2058),[11]⟩,
  ⟨(2077,2118),[23]⟩,
  ⟨(2095,2099),[9]⟩,
  ⟨(2112,2131),[20]⟩,
  ⟨(2113,2120),[12]⟩,
  ⟨(2149,2167),[28]⟩,
  ⟨(2161,2179),[4]⟩,
  ⟨(2168,2174),[27]⟩,
  ⟨(2432,2452),[24]⟩,
  ⟨(2435,2480),[15]⟩,
  ⟨(2458,2460),[13]⟩,
  ⟨(2479,2493),[21]⟩,
  ⟨(2500,2521),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1350
