module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1530
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (275, 276), (318, 312), (299, 296), (305, 306), (299, 302), (353, 353), (268, 263), (295, 299), (292, 291), (326, 327), (353, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1181,1184),[3]⟩,
  ⟨(1204,1208),[1]⟩,
  ⟨(1206,1208),[26]⟩,
  ⟨(1247,1252),[8]⟩,
  ⟨(1436,1439),[14]⟩,
  ⟨(1461,1475),[18]⟩,
  ⟨(1494,1497),[16]⟩,
  ⟨(1537,1541),[25]⟩,
  ⟨(1559,1563),[7]⟩,
  ⟨(1614,1625),[2]⟩,
  ⟨(1616,1627),[0]⟩,
  ⟨(1619,1623),[6]⟩,
  ⟨(1805,1808),[22]⟩,
  ⟨(1837,1838),[5]⟩,
  ⟨(1843,1846),[10]⟩,
  ⟨(1855,1870),[19]⟩,
  ⟨(2071,2083),[20]⟩,
  ⟨(2091,2093),[23]⟩,
  ⟨(2111,2116),[11]⟩,
  ⟨(2114,2127),[28]⟩,
  ⟨(2116,2129),[27]⟩,
  ⟨(2169,2171),[9]⟩,
  ⟨(2169,2174),[12]⟩,
  ⟨(2173,2175),[4]⟩,
  ⟨(2451,2464),[21]⟩,
  ⟨(2454,2470),[15]⟩,
  ⟨(2461,2462),[24]⟩,
  ⟨(2472,2480),[13]⟩,
  ⟨(2498,2514),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1530
