module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R553
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 313), (316, 319), (378, 379), (276, 273), (311, 313), (254, 252), (323, 322), (273, 270), (288, 285), (291, 293), (299, 298), (305, 302)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1170,1175),[26]⟩,
  ⟨(1173,1180),[8]⟩,
  ⟨(1239,1243),[1, 3]⟩,
  ⟨(1406,1413),[16]⟩,
  ⟨(1407,1419),[25]⟩,
  ⟨(1427,1432),[14]⟩,
  ⟨(1467,1472),[6]⟩,
  ⟨(1528,1531),[18]⟩,
  ⟨(1572,1578),[7]⟩,
  ⟨(1620,1621),[2]⟩,
  ⟨(1629,1630),[0]⟩,
  ⟨(1773,1779),[19]⟩,
  ⟨(1790,1797),[10]⟩,
  ⟨(1827,1832),[22]⟩,
  ⟨(1846,1848),[5]⟩,
  ⟨(2036,2042),[12]⟩,
  ⟨(2054,2060),[23]⟩,
  ⟨(2057,2061),[11]⟩,
  ⟨(2113,2114),[4]⟩,
  ⟨(2144,2145),[20]⟩,
  ⟨(2146,2150),[28]⟩,
  ⟨(2155,2159),[27]⟩,
  ⟨(2189,2191),[9]⟩,
  ⟨(2390,2396),[21]⟩,
  ⟨(2395,2404),[13]⟩,
  ⟨(2409,2421),[17]⟩,
  ⟨(2430,2436),[15]⟩,
  ⟨(2432,2439),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R553
