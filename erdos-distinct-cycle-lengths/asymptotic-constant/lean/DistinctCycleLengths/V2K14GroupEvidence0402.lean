module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R402
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(338, 341), (270, 271), (336, 335), (322, 325), (288, 290), (351, 353), (338, 338), (322, 322), (272, 274), (252, 252), (307, 304), (302, 300)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1186),[26]⟩,
  ⟨(1184,1189),[8]⟩,
  ⟨(1203,1206),[1]⟩,
  ⟨(1209,1211),[3]⟩,
  ⟨(1547,1550),[6]⟩,
  ⟨(1548,1553),[2]⟩,
  ⟨(1553,1554),[25]⟩,
  ⟨(1570,1575),[18]⟩,
  ⟨(1590,1594),[16]⟩,
  ⟨(1602,1604),[0]⟩,
  ⟨(1603,1612),[14]⟩,
  ⟨(1606,1613),[7]⟩,
  ⟨(1811,1815),[10]⟩,
  ⟨(1824,1827),[19]⟩,
  ⟨(1872,1875),[5]⟩,
  ⟨(1889,1893),[22]⟩,
  ⟨(2058,2061),[28]⟩,
  ⟨(2097,2099),[20]⟩,
  ⟨(2110,2114),[27]⟩,
  ⟨(2130,2136),[12]⟩,
  ⟨(2133,2137),[9]⟩,
  ⟨(2139,2145),[4]⟩,
  ⟨(2143,2151),[23]⟩,
  ⟨(2143,2154),[11]⟩,
  ⟨(2451,2453),[21]⟩,
  ⟨(2480,2484),[13]⟩,
  ⟨(2529,2534),[15]⟩,
  ⟨(2552,2557),[24]⟩,
  ⟨(2616,2618),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R402
