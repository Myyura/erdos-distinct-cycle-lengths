module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1637
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 283), (324, 326), (322, 325), (325, 322), (327, 330), (324, 323), (323, 319), (283, 280), (304, 293), (274, 273), (313, 315), (283, 284)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1169,1185),[26]⟩,
  ⟨(1191,1193),[6]⟩,
  ⟨(1211,1213),[15]⟩,
  ⟨(1213,1222),[0]⟩,
  ⟨(1533,1543),[13]⟩,
  ⟨(1542,1555),[7]⟩,
  ⟨(1543,1556),[22]⟩,
  ⟨(1548,1562),[8]⟩,
  ⟨(1566,1567),[3]⟩,
  ⟨(1566,1573),[2]⟩,
  ⟨(1569,1577),[1]⟩,
  ⟨(1570,1572),[17]⟩,
  ⟨(1814,1830),[25]⟩,
  ⟨(1820,1832),[11]⟩,
  ⟨(1840,1845),[5]⟩,
  ⟨(1864,1867),[16]⟩,
  ⟨(2095,2102),[14]⟩,
  ⟨(2096,2103),[28]⟩,
  ⟨(2100,2106),[27]⟩,
  ⟨(2115,2125),[23]⟩,
  ⟨(2125,2132),[19]⟩,
  ⟨(2131,2132),[18]⟩,
  ⟨(2131,2139),[20]⟩,
  ⟨(2136,2138),[4]⟩,
  ⟨(2465,2477),[10]⟩,
  ⟨(2468,2477),[24]⟩,
  ⟨(2476,2483),[12]⟩,
  ⟨(2490,2491),[21]⟩,
  ⟨(2553,2562),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1637
