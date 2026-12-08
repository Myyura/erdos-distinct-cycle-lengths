module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R388
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (296, 299), (300, 297), (352, 350), (268, 270), (328, 332), (280, 279), (320, 323), (300, 302), (296, 299), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1194),[8]⟩,
  ⟨(1196,1203),[26]⟩,
  ⟨(1204,1209),[1]⟩,
  ⟨(1220,1227),[3]⟩,
  ⟨(1422,1424),[0]⟩,
  ⟨(1483,1484),[2]⟩,
  ⟨(1512,1518),[6]⟩,
  ⟨(1532,1536),[7]⟩,
  ⟨(1556,1565),[25]⟩,
  ⟨(1572,1573),[18]⟩,
  ⟨(1600,1608),[14]⟩,
  ⟨(1604,1611),[16]⟩,
  ⟨(1788,1793),[19]⟩,
  ⟨(1824,1832),[22]⟩,
  ⟨(1832,1838),[5]⟩,
  ⟨(1860,1863),[10]⟩,
  ⟨(2044,2055),[4]⟩,
  ⟨(2060,2067),[27]⟩,
  ⟨(2088,2102),[23]⟩,
  ⟨(2120,2128),[28]⟩,
  ⟨(2132,2133),[9]⟩,
  ⟨(2156,2165),[11]⟩,
  ⟨(2160,2168),[12]⟩,
  ⟨(2168,2174),[20]⟩,
  ⟨(2416,2422),[15]⟩,
  ⟨(2436,2443),[24]⟩,
  ⟨(2456,2462),[21]⟩,
  ⟨(2488,2492),[13]⟩,
  ⟨(2492,2493),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R388
