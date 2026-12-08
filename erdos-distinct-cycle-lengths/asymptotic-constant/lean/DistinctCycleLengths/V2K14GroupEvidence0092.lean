module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R92
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 314), (316, 320), (378, 380), (276, 272), (311, 314), (254, 252), (323, 322), (273, 270), (288, 284), (291, 294), (299, 298), (305, 302)]
def word : Nat → Nat := fun i => (masks0_55[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1180),[8]⟩,
  ⟨(1176,1178),[14]⟩,
  ⟨(1216,1218),[6]⟩,
  ⟨(1239,1246),[3]⟩,
  ⟨(1406,1413),[16]⟩,
  ⟨(1406,1419),[24]⟩,
  ⟨(1422,1429),[25]⟩,
  ⟨(1493,1498),[1]⟩,
  ⟨(1572,1578),[7]⟩,
  ⟨(1576,1578),[21]⟩,
  ⟨(1592,1600),[5]⟩,
  ⟨(1630,1632),[0]⟩,
  ⟨(1782,1785),[18]⟩,
  ⟨(1784,1788),[12]⟩,
  ⟨(1804,1806),[22]⟩,
  ⟨(1874,1875),[2]⟩,
  ⟨(2026,2033),[19]⟩,
  ⟨(2042,2051),[10]⟩,
  ⟨(2058,2061),[11]⟩,
  ⟨(2113,2118),[4]⟩,
  ⟨(2144,2148),[20]⟩,
  ⟨(2144,2150),[13]⟩,
  ⟨(2148,2150),[28]⟩,
  ⟨(2180,2182),[15]⟩,
  ⟨(2410,2413),[26]⟩,
  ⟨(2410,2421),[17]⟩,
  ⟨(2414,2416),[27]⟩,
  ⟨(2434,2439),[23]⟩,
  ⟨(2442,2445),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R92
