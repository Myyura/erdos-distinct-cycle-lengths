module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R423
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (277, 276), (321, 318), (297, 296), (306, 307), (301, 305), (350, 353), (269, 268), (294, 297), (290, 291), (326, 329), (352, 352)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1190),[3]⟩,
  ⟨(1203,1209),[26]⟩,
  ⟨(1207,1211),[1]⟩,
  ⟨(1249,1252),[8]⟩,
  ⟨(1442,1444),[14]⟩,
  ⟨(1472,1475),[18]⟩,
  ⟨(1499,1505),[16]⟩,
  ⟨(1542,1551),[25]⟩,
  ⟨(1560,1563),[7]⟩,
  ⟨(1619,1630),[6]⟩,
  ⟨(1626,1628),[2]⟩,
  ⟨(1627,1629),[0]⟩,
  ⟨(1812,1817),[22]⟩,
  ⟨(1842,1849),[5]⟩,
  ⟨(1844,1849),[10]⟩,
  ⟨(1864,1867),[19]⟩,
  ⟨(2085,2086),[20]⟩,
  ⟨(2097,2104),[23]⟩,
  ⟨(2107,2117),[11]⟩,
  ⟨(2129,2131),[28]⟩,
  ⟨(2130,2132),[27]⟩,
  ⟨(2164,2178),[12]⟩,
  ⟨(2171,2176),[9]⟩,
  ⟨(2174,2183),[4]⟩,
  ⟨(2459,2464),[21]⟩,
  ⟨(2465,2476),[24]⟩,
  ⟨(2473,2475),[15]⟩,
  ⟨(2479,2487),[13]⟩,
  ⟨(2514,2520),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R423
