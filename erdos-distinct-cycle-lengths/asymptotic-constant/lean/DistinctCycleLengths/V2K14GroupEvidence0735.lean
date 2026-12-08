module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R735
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 304), (302, 300), (301, 295), (355, 349), (273, 271), (336, 334), (283, 278), (326, 324), (306, 303), (302, 300), (341, 336), (276, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1195,1210),[8]⟩,
  ⟨(1205,1217),[26]⟩,
  ⟨(1211,1224),[1]⟩,
  ⟨(1229,1241),[3]⟩,
  ⟨(1420,1441),[0]⟩,
  ⟨(1481,1503),[2]⟩,
  ⟨(1520,1538),[6]⟩,
  ⟨(1529,1553),[7]⟩,
  ⟨(1569,1585),[25]⟩,
  ⟨(1572,1592),[18]⟩,
  ⟨(1611,1627),[14]⟩,
  ⟨(1614,1631),[16]⟩,
  ⟨(1794,1815),[19]⟩,
  ⟨(1834,1854),[22]⟩,
  ⟨(1840,1861),[5]⟩,
  ⟨(1864,1888),[10]⟩,
  ⟨(2059,2080),[4]⟩,
  ⟨(2069,2092),[27]⟩,
  ⟨(2108,2127),[23]⟩,
  ⟨(2130,2154),[28]⟩,
  ⟨(2132,2161),[9]⟩,
  ⟨(2168,2192),[11]⟩,
  ⟨(2171,2196),[12]⟩,
  ⟨(2175,2200),[20]⟩,
  ⟨(2423,2452),[15]⟩,
  ⟨(2445,2474),[24]⟩,
  ⟨(2463,2493),[21]⟩,
  ⟨(2492,2526),[17]⟩,
  ⟨(2493,2525),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R735
