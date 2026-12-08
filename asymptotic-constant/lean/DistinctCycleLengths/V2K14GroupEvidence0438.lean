module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R438
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 299), (277, 273), (331, 335), (279, 278), (313, 315), (316, 316), (341, 337), (304, 304), (306, 309), (274, 277), (347, 351), (331, 335)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1201),[3]⟩,
  ⟨(1225,1227),[26]⟩,
  ⟨(1229,1237),[8]⟩,
  ⟨(1234,1238),[1]⟩,
  ⟨(1470,1473),[14]⟩,
  ⟨(1485,1493),[18]⟩,
  ⟨(1554,1558),[7]⟩,
  ⟨(1559,1564),[16]⟩,
  ⟨(1604,1615),[25]⟩,
  ⟨(1609,1616),[6]⟩,
  ⟨(1613,1621),[0]⟩,
  ⟨(1627,1631),[2]⟩,
  ⟨(1837,1845),[10]⟩,
  ⟨(1842,1846),[19]⟩,
  ⟨(1874,1875),[22]⟩,
  ⟨(1878,1893),[5]⟩,
  ⟨(2089,2090),[11]⟩,
  ⟨(2125,2133),[20]⟩,
  ⟨(2144,2151),[23]⟩,
  ⟨(2149,2152),[4]⟩,
  ⟨(2156,2174),[27]⟩,
  ⟨(2170,2184),[28]⟩,
  ⟨(2176,2183),[12]⟩,
  ⟨(2194,2198),[9]⟩,
  ⟨(2450,2454),[21]⟩,
  ⟨(2481,2500),[13]⟩,
  ⟨(2492,2493),[15]⟩,
  ⟨(2546,2555),[17]⟩,
  ⟨(2555,2566),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R438
