module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1244
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 275), (304, 322), (266, 277), (275, 297), (275, 273), (171, 161), (276, 256), (356, 338), (324, 363), (323, 313), (272, 300), (295, 275)]
def word : Nat → Nat := fun i => (masks0_95[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(893,912),[3]⟩,
  ⟨(956,957),[22]⟩,
  ⟨(1098,1126),[1]⟩,
  ⟨(1100,1131),[0]⟩,
  ⟨(1385,1412),[13]⟩,
  ⟨(1393,1401),[14]⟩,
  ⟨(1458,1492),[4]⟩,
  ⟨(1502,1571),[23]⟩,
  ⟨(1632,1698),[9]⟩,
  ⟨(1641,1694),[8]⟩,
  ⟨(1643,1693),[21]⟩,
  ⟨(1645,1674),[6]⟩,
  ⟨(1657,1695),[19]⟩,
  ⟨(1661,1686),[18]⟩,
  ⟨(1679,1680),[2]⟩,
  ⟨(1925,1949),[16]⟩,
  ⟨(1926,1962),[12]⟩,
  ⟨(1929,1940),[17]⟩,
  ⟨(1930,1942),[10]⟩,
  ⟨(1938,1939),[11]⟩,
  ⟨(1942,1943),[15]⟩,
  ⟨(2038,2040),[5]⟩,
  ⟨(2083,2125),[24]⟩,
  ⟨(2186,2224),[7]⟩,
  ⟨(2193,2234),[20]⟩,
  ⟨(2444,2483),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1244
