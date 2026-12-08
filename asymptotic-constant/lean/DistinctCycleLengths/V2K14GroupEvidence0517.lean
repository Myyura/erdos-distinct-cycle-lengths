module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R517
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 296), (271, 270), (311, 308), (291, 290), (303, 304), (303, 307), (350, 353), (263, 262), (295, 298), (287, 288), (326, 329), (346, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1173),[3]⟩,
  ⟨(1195,1199),[1]⟩,
  ⟨(1195,1201),[26]⟩,
  ⟨(1235,1238),[8]⟩,
  ⟨(1423,1425),[14]⟩,
  ⟨(1444,1447),[18]⟩,
  ⟨(1486,1492),[16]⟩,
  ⟨(1533,1542),[25]⟩,
  ⟨(1542,1545),[7]⟩,
  ⟨(1604,1606),[2]⟩,
  ⟨(1605,1607),[0]⟩,
  ⟨(1612,1623),[6]⟩,
  ⟨(1793,1798),[22]⟩,
  ⟨(1824,1829),[10]⟩,
  ⟨(1825,1832),[5]⟩,
  ⟨(1840,1843),[19]⟩,
  ⟨(2051,2052),[20]⟩,
  ⟨(2076,2083),[23]⟩,
  ⟨(2092,2102),[11]⟩,
  ⟨(2099,2101),[28]⟩,
  ⟨(2100,2102),[27]⟩,
  ⟨(2147,2152),[9]⟩,
  ⟨(2155,2164),[4]⟩,
  ⟨(2155,2169),[12]⟩,
  ⟨(2429,2434),[21]⟩,
  ⟨(2438,2440),[15]⟩,
  ⟨(2446,2457),[24]⟩,
  ⟨(2454,2462),[13]⟩,
  ⟨(2485,2491),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R517
