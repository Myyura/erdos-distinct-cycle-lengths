module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R705
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(232, 232), (284, 284), (323, 325), (335, 336), (256, 256), (323, 325), (292, 292), (264, 265), (300, 300), (284, 284), (332, 333), (336, 336)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1147,1149),[0]⟩,
  ⟨(1183,1184),[7]⟩,
  ⟨(1183,1185),[1]⟩,
  ⟨(1184,1185),[26]⟩,
  ⟨(1211,1215),[16]⟩,
  ⟨(1214,1218),[3]⟩,
  ⟨(1659,1662),[21, 25]⟩,
  ⟨(1696,1697),[9]⟩,
  ⟨(1715,1717),[4]⟩,
  ⟨(1730,1734),[14, 17]⟩,
  ⟨(1767,1769),[18]⟩,
  ⟨(1779,1783),[19]⟩,
  ⟨(1810,1815),[23]⟩,
  ⟨(1818,1821),[8]⟩,
  ⟨(1829,1835),[5]⟩,
  ⟨(1830,1835),[22]⟩,
  ⟨(1866,1870),[2, 6]⟩,
  ⟨(1867,1870),[10, 13]⟩,
  ⟨(2280,2282),[20]⟩,
  ⟨(2342,2347),[12]⟩,
  ⟨(2378,2383),[27]⟩,
  ⟨(2386,2389),[11]⟩,
  ⟨(2413,2419),[15]⟩,
  ⟨(2445,2452),[24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R705
