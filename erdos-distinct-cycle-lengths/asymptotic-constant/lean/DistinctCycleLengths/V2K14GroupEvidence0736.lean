module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R736
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 304), (302, 298), (301, 296), (355, 350), (273, 270), (336, 332), (283, 278), (326, 322), (306, 302), (302, 298), (341, 336), (276, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1210),[8]⟩,
  ⟨(1200,1217),[26]⟩,
  ⟨(1208,1224),[1]⟩,
  ⟨(1224,1241),[3]⟩,
  ⟨(1420,1441),[0]⟩,
  ⟨(1480,1503),[2]⟩,
  ⟨(1516,1538),[6]⟩,
  ⟨(1530,1553),[7]⟩,
  ⟨(1564,1585),[25]⟩,
  ⟨(1570,1592),[18]⟩,
  ⟨(1606,1627),[14]⟩,
  ⟨(1610,1631),[16]⟩,
  ⟨(1790,1815),[19]⟩,
  ⟨(1828,1854),[22]⟩,
  ⟨(1836,1861),[5]⟩,
  ⟨(1862,1888),[10]⟩,
  ⟨(2052,2080),[4]⟩,
  ⟨(2064,2092),[27]⟩,
  ⟨(2100,2127),[23]⟩,
  ⟨(2124,2154),[28]⟩,
  ⟨(2130,2161),[9]⟩,
  ⟨(2162,2192),[11]⟩,
  ⟨(2166,2196),[12]⟩,
  ⟨(2170,2200),[20]⟩,
  ⟨(2418,2452),[15]⟩,
  ⟨(2440,2474),[24]⟩,
  ⟨(2458,2493),[21]⟩,
  ⟨(2490,2525),[13]⟩,
  ⟨(2490,2526),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R736
