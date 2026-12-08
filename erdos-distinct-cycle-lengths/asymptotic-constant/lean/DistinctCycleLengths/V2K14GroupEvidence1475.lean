module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1475
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(343, 339), (267, 273), (342, 345), (328, 323), (287, 292), (290, 294), (342, 345), (265, 256), (276, 276), (322, 320), (317, 309), (310, 305)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1201),[8]⟩,
  ⟨(1197,1205),[26]⟩,
  ⟨(1213,1214),[1]⟩,
  ⟨(1221,1232),[3]⟩,
  ⟨(1440,1458),[25]⟩,
  ⟨(1474,1487),[16]⟩,
  ⟨(1485,1493),[14]⟩,
  ⟨(1573,1581),[6]⟩,
  ⟨(1577,1578),[2]⟩,
  ⟨(1583,1600),[18]⟩,
  ⟨(1624,1626),[0]⟩,
  ⟨(1628,1631),[7]⟩,
  ⟨(1782,1789),[22]⟩,
  ⟨(1825,1841),[10]⟩,
  ⟨(1841,1854),[19]⟩,
  ⟨(1899,1901),[5]⟩,
  ⟨(2035,2038),[23]⟩,
  ⟨(2084,2099),[28]⟩,
  ⟨(2118,2128),[20]⟩,
  ⟨(2133,2145),[27]⟩,
  ⟨(2159,2162),[12]⟩,
  ⟨(2159,2163),[9]⟩,
  ⟨(2161,2168),[4]⟩,
  ⟨(2168,2170),[11]⟩,
  ⟨(2431,2433),[15]⟩,
  ⟨(2456,2462),[24]⟩,
  ⟨(2470,2494),[21]⟩,
  ⟨(2511,2528),[13]⟩,
  ⟨(2516,2537),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1475
