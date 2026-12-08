module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R999
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(168, 159), (148, 137), (172, 171), (160, 175), (144, 146), (144, 140), (172, 172), (132, 132), (130, 132), (160, 160), (154, 157), (156, 154)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1214),[8]⟩,
  ⟨(1188,1192),[26]⟩,
  ⟨(1198,1228),[1]⟩,
  ⟨(1216,1248),[3]⟩,
  ⟨(1430,1432),[25]⟩,
  ⟨(1468,1500),[16]⟩,
  ⟨(1486,1504),[14]⟩,
  ⟨(1566,1572),[6]⟩,
  ⟨(1582,1604),[2]⟩,
  ⟨(1584,1594),[18]⟩,
  ⟨(1604,1618),[7]⟩,
  ⟨(1604,1624),[0]⟩,
  ⟨(1768,1796),[22]⟩,
  ⟨(1828,1832),[10]⟩,
  ⟨(1848,1878),[19]⟩,
  ⟨(1866,1884),[5]⟩,
  ⟨(2000,2044),[23]⟩,
  ⟨(2086,2104),[28]⟩,
  ⟨(2108,2124),[27]⟩,
  ⟨(2128,2164),[12]⟩,
  ⟨(2136,2184),[4]⟩,
  ⟨(2140,2156),[20]⟩,
  ⟨(2150,2164),[11]⟩,
  ⟨(2160,2180),[9]⟩,
  ⟨(2418,2432),[24]⟩,
  ⟨(2454,2456),[15]⟩,
  ⟨(2488,2496),[13]⟩,
  ⟨(2492,2500),[21]⟩,
  ⟨(2516,2520),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R999
