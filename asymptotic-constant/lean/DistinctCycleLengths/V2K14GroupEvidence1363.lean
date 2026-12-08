module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1363
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 297), (279, 276), (327, 330), (297, 297), (311, 313), (297, 296), (343, 340), (303, 303), (303, 305), (271, 273), (343, 346), (327, 330)]
def word : Nat → Nat := fun i => (masks0_75[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1206,1207),[7]⟩,
  ⟨(1206,1213),[4]⟩,
  ⟨(1220,1221),[26]⟩,
  ⟨(1228,1232),[1]⟩,
  ⟨(1469,1471),[14]⟩,
  ⟨(1525,1532),[22]⟩,
  ⟨(1533,1537),[3]⟩,
  ⟨(1541,1548),[21]⟩,
  ⟨(1551,1555),[16]⟩,
  ⟨(1603,1610),[0]⟩,
  ⟨(1613,1617),[10]⟩,
  ⟨(1619,1622),[2]⟩,
  ⟨(1812,1819),[6]⟩,
  ⟨(1818,1820),[18]⟩,
  ⟨(1876,1887),[9]⟩,
  ⟨(1884,1888),[23]⟩,
  ⟨(2083,2088),[19]⟩,
  ⟨(2084,2085),[11]⟩,
  ⟨(2137,2151),[27]⟩,
  ⟨(2153,2163),[28]⟩,
  ⟨(2155,2157),[8]⟩,
  ⟨(2163,2170),[24]⟩,
  ⟨(2165,2170),[12]⟩,
  ⟨(2171,2175),[5]⟩,
  ⟨(2460,2474),[13]⟩,
  ⟨(2484,2485),[15]⟩,
  ⟨(2490,2494),[25]⟩,
  ⟨(2490,2498),[20]⟩,
  ⟨(2532,2539),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1363
