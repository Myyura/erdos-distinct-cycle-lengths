module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R91
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(369, 372), (253, 252), (339, 340), (304, 304), (292, 288), (324, 320), (310, 312), (292, 296), (277, 276), (318, 320), (280, 280), (297, 300)]
def word : Nat → Nat := fun i => (masks0_72[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1184),[23]⟩,
  ⟨(1192,1194),[1]⟩,
  ⟨(1206,1208),[19]⟩,
  ⟨(1212,1213),[0]⟩,
  ⟨(1468,1477),[9]⟩,
  ⟨(1491,1492),[27]⟩,
  ⟨(1500,1504),[5]⟩,
  ⟨(1524,1527),[7]⟩,
  ⟨(1529,1532),[6]⟩,
  ⟨(1586,1592),[8]⟩,
  ⟨(1614,1624),[15]⟩,
  ⟨(1628,1632),[3]⟩,
  ⟨(1795,1796),[22]⟩,
  ⟨(1798,1800),[12]⟩,
  ⟨(1816,1824),[20]⟩,
  ⟨(1900,1901),[2]⟩,
  ⟨(2040,2042),[10]⟩,
  ⟨(2056,2064),[28]⟩,
  ⟨(2070,2072),[17]⟩,
  ⟨(2099,2100),[18]⟩,
  ⟨(2124,2125),[25]⟩,
  ⟨(2149,2156),[16]⟩,
  ⟨(2163,2164),[4]⟩,
  ⟨(2184,2192),[26]⟩,
  ⟨(2408,2416),[14]⟩,
  ⟨(2412,2417),[11]⟩,
  ⟨(2483,2484),[24]⟩,
  ⟨(2521,2524),[13]⟩,
  ⟨(2523,2532),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R91
