module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R574
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 313), (312, 316), (376, 378), (280, 276), (308, 311), (256, 254), (324, 323), (276, 273), (292, 288), (288, 291), (300, 299), (308, 305)]
def word : Nat → Nat := fun i => (masks0_55[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1180),[14]⟩,
  ⟨(1180,1188),[8]⟩,
  ⟨(1218,1220),[6]⟩,
  ⟨(1232,1239),[3]⟩,
  ⟨(1413,1420),[16]⟩,
  ⟨(1419,1432),[24]⟩,
  ⟨(1429,1436),[25]⟩,
  ⟨(1488,1493),[1]⟩,
  ⟨(1578,1580),[21]⟩,
  ⟨(1578,1584),[7]⟩,
  ⟨(1584,1592),[5]⟩,
  ⟨(1628,1630),[0]⟩,
  ⟨(1785,1788),[18]⟩,
  ⟨(1788,1792),[12]⟩,
  ⟨(1806,1808),[22]⟩,
  ⟨(1875,1876),[2]⟩,
  ⟨(2033,2040),[19]⟩,
  ⟨(2051,2060),[10]⟩,
  ⟨(2061,2064),[11]⟩,
  ⟨(2108,2113),[4]⟩,
  ⟨(2140,2144),[20]⟩,
  ⟨(2150,2152),[28]⟩,
  ⟨(2150,2156),[13]⟩,
  ⟨(2182,2184),[15]⟩,
  ⟨(2412,2414),[27]⟩,
  ⟨(2413,2416),[26]⟩,
  ⟨(2421,2432),[17]⟩,
  ⟨(2439,2444),[23]⟩,
  ⟨(2445,2448),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R574
