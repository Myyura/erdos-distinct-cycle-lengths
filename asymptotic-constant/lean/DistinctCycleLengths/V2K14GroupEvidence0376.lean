module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R376
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 312), (308, 312), (374, 376), (284, 280), (305, 308), (258, 256), (325, 324), (279, 276), (296, 292), (285, 288), (301, 300), (311, 308)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1185),[26]⟩,
  ⟨(1188,1196),[8]⟩,
  ⟨(1225,1232),[1, 3]⟩,
  ⟨(1420,1427),[16]⟩,
  ⟨(1432,1445),[25]⟩,
  ⟨(1436,1440),[14]⟩,
  ⟨(1476,1480),[6]⟩,
  ⟨(1532,1533),[18]⟩,
  ⟨(1584,1590),[7]⟩,
  ⟨(1619,1620),[2]⟩,
  ⟨(1626,1628),[0]⟩,
  ⟨(1784,1789),[19]⟩,
  ⟨(1804,1811),[10]⟩,
  ⟨(1834,1840),[5]⟩,
  ⟨(1836,1840),[22]⟩,
  ⟨(2048,2054),[12]⟩,
  ⟨(2064,2067),[11]⟩,
  ⟨(2064,2068),[23]⟩,
  ⟨(2103,2108),[4]⟩,
  ⟨(2136,2140),[20]⟩,
  ⟨(2152,2154),[28]⟩,
  ⟨(2160,2161),[27]⟩,
  ⟨(2192,2193),[9]⟩,
  ⟨(2400,2404),[21]⟩,
  ⟨(2412,2420),[13]⟩,
  ⟨(2432,2443),[17]⟩,
  ⟨(2440,2444),[15]⟩,
  ⟨(2444,2449),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R376
