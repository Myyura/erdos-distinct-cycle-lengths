module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R672
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 280), (313, 313), (278, 277), (288, 288), (305, 305), (366, 365), (320, 320), (323, 323), (269, 268), (270, 269), (302, 301), (350, 349)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1182),[26]⟩,
  ⟨(1199,1200),[1]⟩,
  ⟨(1210,1212),[8]⟩,
  ⟨(1224,1227),[3]⟩,
  ⟨(1433,1435),[7]⟩,
  ⟨(1437,1439),[18]⟩,
  ⟨(1531,1533),[0]⟩,
  ⟨(1560,1563),[2]⟩,
  ⟨(1569,1570),[14]⟩,
  ⟨(1582,1584),[16]⟩,
  ⟨(1604,1608),[6]⟩,
  ⟨(1606,1610),[25]⟩,
  ⟨(1797,1801),[5]⟩,
  ⟨(1799,1802),[10]⟩,
  ⟨(1854,1856),[19]⟩,
  ⟨(1866,1869),[22]⟩,
  ⟨(2071,2075),[27]⟩,
  ⟨(2072,2075),[9]⟩,
  ⟨(2076,2079),[20]⟩,
  ⟨(2100,2105),[28]⟩,
  ⟨(2103,2106),[11]⟩,
  ⟨(2116,2120),[12]⟩,
  ⟨(2201,2204),[4]⟩,
  ⟨(2203,2206),[23]⟩,
  ⟨(2397,2403),[13]⟩,
  ⟨(2439,2443),[24]⟩,
  ⟨(2443,2446),[21]⟩,
  ⟨(2503,2507),[17]⟩,
  ⟨(2540,2543),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R672
