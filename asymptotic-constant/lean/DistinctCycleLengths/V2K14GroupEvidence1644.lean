module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1644
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 312), (299, 300), (317, 317), (317, 317), (292, 286), (327, 330), (333, 333), (287, 288), (287, 284), (222, 226), (320, 321), (316, 318)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1129,1131),[26]⟩,
  ⟨(1165,1173),[3]⟩,
  ⟨(1205,1212),[8]⟩,
  ⟨(1219,1229),[1]⟩,
  ⟨(1460,1461),[18]⟩,
  ⟨(1518,1528),[6]⟩,
  ⟨(1537,1541),[25]⟩,
  ⟨(1542,1543),[16]⟩,
  ⟨(1547,1548),[14]⟩,
  ⟨(1563,1572),[7]⟩,
  ⟨(1566,1576),[0]⟩,
  ⟨(1585,1589),[2]⟩,
  ⟨(1767,1768),[19]⟩,
  ⟨(1792,1796),[5]⟩,
  ⟨(1850,1852),[22]⟩,
  ⟨(1852,1857),[10]⟩,
  ⟨(2031,2039),[27]⟩,
  ⟨(2048,2054),[28]⟩,
  ⟨(2054,2055),[20]⟩,
  ⟨(2097,2098),[12]⟩,
  ⟨(2102,2103),[11]⟩,
  ⟨(2105,2107),[4]⟩,
  ⟨(2118,2126),[23]⟩,
  ⟨(2158,2165),[9]⟩,
  ⟨(2412,2415),[21]⟩,
  ⟨(2424,2425),[13]⟩,
  ⟨(2471,2481),[24]⟩,
  ⟨(2488,2489),[15]⟩,
  ⟨(2535,2536),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1644
