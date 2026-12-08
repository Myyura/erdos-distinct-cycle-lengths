module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1404
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(339, 342), (270, 271), (335, 334), (323, 326), (289, 291), (352, 354), (338, 338), (322, 322), (273, 275), (252, 252), (306, 303), (301, 299)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1185,1187),[26]⟩,
  ⟨(1186,1191),[8]⟩,
  ⟨(1204,1207),[1]⟩,
  ⟨(1209,1211),[3]⟩,
  ⟨(1545,1550),[2]⟩,
  ⟨(1546,1549),[6]⟩,
  ⟨(1553,1554),[25]⟩,
  ⟨(1571,1576),[18]⟩,
  ⟨(1592,1596),[16]⟩,
  ⟨(1602,1604),[0]⟩,
  ⟨(1606,1615),[14]⟩,
  ⟨(1608,1615),[7]⟩,
  ⟨(1812,1816),[10]⟩,
  ⟨(1825,1828),[19]⟩,
  ⟨(1873,1876),[5]⟩,
  ⟨(1890,1894),[22]⟩,
  ⟨(2056,2059),[28]⟩,
  ⟨(2097,2099),[20]⟩,
  ⟨(2111,2115),[27]⟩,
  ⟨(2133,2139),[12]⟩,
  ⟨(2134,2138),[9]⟩,
  ⟨(2141,2147),[4]⟩,
  ⟨(2146,2154),[23]⟩,
  ⟨(2147,2158),[11]⟩,
  ⟨(2451,2453),[21]⟩,
  ⟨(2481,2485),[13]⟩,
  ⟨(2530,2535),[15]⟩,
  ⟨(2554,2559),[24]⟩,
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1404
