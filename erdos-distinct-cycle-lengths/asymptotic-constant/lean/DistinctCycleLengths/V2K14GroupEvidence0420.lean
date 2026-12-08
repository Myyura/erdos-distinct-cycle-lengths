module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R420
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 297), (279, 279), (326, 325), (299, 299), (304, 305), (294, 296), (345, 347), (271, 271), (289, 291), (288, 289), (321, 323), (352, 352)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1187,1189),[3]⟩,
  ⟨(1193,1198),[26]⟩,
  ⟨(1200,1204),[1]⟩,
  ⟨(1244,1247),[8]⟩,
  ⟨(1439,1442),[14]⟩,
  ⟨(1480,1481),[18]⟩,
  ⟨(1489,1494),[16]⟩,
  ⟨(1527,1533),[25]⟩,
  ⟨(1555,1559),[7]⟩,
  ⟨(1600,1607),[6]⟩,
  ⟨(1623,1626),[0, 2]⟩,
  ⟨(1804,1809),[22]⟩,
  ⟨(1829,1835),[5]⟩,
  ⟨(1836,1841),[10]⟩,
  ⟨(1859,1863),[19]⟩,
  ⟨(2085,2091),[23]⟩,
  ⟨(2088,2091),[20]⟩,
  ⟨(2090,2098),[11]⟩,
  ⟨(2126,2130),[27, 28]⟩,
  ⟨(2140,2150),[12]⟩,
  ⟨(2158,2165),[4]⟩,
  ⟨(2163,2169),[9]⟩,
  ⟨(2446,2455),[24]⟩,
  ⟨(2451,2457),[21]⟩,
  ⟨(2465,2472),[13]⟩,
  ⟨(2470,2474),[15]⟩,
  ⟨(2504,2510),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R420
