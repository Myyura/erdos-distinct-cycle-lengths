module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R88
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(155, 156), (152, 156), (186, 188), (144, 140), (151, 154), (130, 128), (163, 162), (141, 138), (150, 146), (141, 144), (151, 150), (157, 154)]
def word : Nat → Nat := fun i => (masks0_55[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1184),[14]⟩,
  ⟨(1188,1204),[8]⟩,
  ⟨(1218,1232),[3]⟩,
  ⟨(1220,1224),[6]⟩,
  ⟨(1420,1434),[16]⟩,
  ⟨(1432,1458),[24]⟩,
  ⟨(1436,1450),[25]⟩,
  ⟨(1478,1488),[1]⟩,
  ⟨(1568,1584),[5]⟩,
  ⟨(1580,1584),[21]⟩,
  ⟨(1584,1596),[7]⟩,
  ⟨(1624,1628),[0]⟩,
  ⟨(1788,1794),[18]⟩,
  ⟨(1792,1800),[12]⟩,
  ⟨(1808,1812),[22]⟩,
  ⟨(1876,1878),[2]⟩,
  ⟨(2040,2054),[19]⟩,
  ⟨(2060,2078),[10]⟩,
  ⟨(2064,2070),[11]⟩,
  ⟨(2098,2108),[4]⟩,
  ⟨(2132,2140),[20]⟩,
  ⟨(2152,2156),[28]⟩,
  ⟨(2156,2168),[13]⟩,
  ⟨(2184,2188),[15]⟩,
  ⟨(2408,2412),[27]⟩,
  ⟨(2416,2422),[26]⟩,
  ⟨(2432,2454),[17]⟩,
  ⟨(2444,2454),[23]⟩,
  ⟨(2448,2454),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R88
