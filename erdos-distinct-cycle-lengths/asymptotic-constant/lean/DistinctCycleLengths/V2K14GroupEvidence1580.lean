module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1580
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 297), (313, 321), (312, 311), (324, 328), (322, 321), (320, 316), (313, 313), (290, 280), (322, 326), (279, 277), (317, 323), (297, 285)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1206),[6]⟩,
  ⟨(1199,1211),[26]⟩,
  ⟨(1214,1239),[0]⟩,
  ⟨(1226,1235),[15]⟩,
  ⟨(1537,1538),[3]⟩,
  ⟨(1550,1551),[22]⟩,
  ⟨(1556,1559),[2]⟩,
  ⟨(1564,1575),[13]⟩,
  ⟨(1568,1573),[17]⟩,
  ⟨(1573,1578),[8]⟩,
  ⟨(1575,1579),[7]⟩,
  ⟨(1578,1580),[1]⟩,
  ⟨(1842,1851),[5]⟩,
  ⟨(1843,1859),[25]⟩,
  ⟨(1846,1858),[16]⟩,
  ⟨(1865,1866),[11]⟩,
  ⟨(2120,2145),[20]⟩,
  ⟨(2122,2146),[19]⟩,
  ⟨(2123,2130),[28]⟩,
  ⟨(2130,2152),[4]⟩,
  ⟨(2140,2168),[18]⟩,
  ⟨(2143,2165),[23]⟩,
  ⟨(2145,2151),[27]⟩,
  ⟨(2147,2159),[14]⟩,
  ⟨(2470,2474),[21]⟩,
  ⟨(2485,2489),[12]⟩,
  ⟨(2487,2504),[24]⟩,
  ⟨(2509,2514),[10]⟩,
  ⟨(2543,2559),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1580
