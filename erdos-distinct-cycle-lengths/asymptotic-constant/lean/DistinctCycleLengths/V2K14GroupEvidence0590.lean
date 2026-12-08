module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R590
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 313), (312, 312), (360, 360), (300, 299), (312, 311), (256, 253), (312, 316), (296, 292), (312, 311), (276, 272), (296, 294), (320, 324)]
def word : Nat → Nat := fun i => (masks0_55[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1197,1204),[3]⟩,
  ⟨(1204,1206),[6]⟩,
  ⟨(1216,1220),[14]⟩,
  ⟨(1244,1245),[8]⟩,
  ⟨(1444,1452),[25]⟩,
  ⟨(1449,1460),[16]⟩,
  ⟨(1474,1480),[24]⟩,
  ⟨(1483,1488),[1]⟩,
  ⟨(1550,1556),[5]⟩,
  ⟨(1591,1592),[21]⟩,
  ⟨(1596,1599),[7]⟩,
  ⟨(1616,1624),[0]⟩,
  ⟨(1789,1800),[18]⟩,
  ⟨(1803,1808),[12]⟩,
  ⟨(1856,1859),[2]⟩,
  ⟨(1863,1864),[22]⟩,
  ⟨(2067,2072),[19]⟩,
  ⟨(2076,2080),[11]⟩,
  ⟨(2100,2101),[4]⟩,
  ⟨(2106,2108),[10]⟩,
  ⟨(2140,2152),[20]⟩,
  ⟨(2165,2172),[28]⟩,
  ⟨(2173,2176),[13]⟩,
  ⟨(2212,2214),[15]⟩,
  ⟨(2421,2428),[27]⟩,
  ⟨(2436,2444),[26]⟩,
  ⟨(2450,2456),[23]⟩,
  ⟨(2451,2452),[17]⟩,
  ⟨(2456,2460),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R590
