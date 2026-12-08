module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R958
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (298, 299), (297, 297), (350, 350), (269, 270), (331, 332), (279, 279), (322, 323), (301, 302), (298, 299), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1194),[8]⟩,
  ⟨(1200,1203),[26]⟩,
  ⟨(1207,1209),[1]⟩,
  ⟨(1224,1227),[3]⟩,
  ⟨(1421,1422),[0]⟩,
  ⟨(1482,1483),[2]⟩,
  ⟨(1516,1518),[6]⟩,
  ⟨(1531,1532),[7]⟩,
  ⟨(1562,1565),[25]⟩,
  ⟨(1571,1573),[18]⟩,
  ⟨(1605,1608),[14]⟩,
  ⟨(1608,1611),[16]⟩,
  ⟨(1790,1793),[19]⟩,
  ⟨(1828,1832),[22]⟩,
  ⟨(1835,1838),[5]⟩,
  ⟨(1861,1863),[10]⟩,
  ⟨(2051,2055),[4]⟩,
  ⟨(2063,2067),[27]⟩,
  ⟨(2097,2102),[23]⟩,
  ⟨(2124,2128),[28]⟩,
  ⟨(2130,2133),[9]⟩,
  ⟨(2161,2165),[11]⟩,
  ⟨(2164,2168),[12]⟩,
  ⟨(2170,2174),[20]⟩,
  ⟨(2418,2422),[15]⟩,
  ⟨(2439,2443),[24]⟩,
  ⟨(2459,2462),[21]⟩,
  ⟨(2489,2492),[13]⟩,
  ⟨(2491,2493),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R958
