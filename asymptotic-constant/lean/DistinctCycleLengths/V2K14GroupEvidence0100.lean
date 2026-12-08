module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R100
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 268), (270, 268), (291, 292), (291, 292), (267, 268), (358, 359), (267, 268), (267, 268), (267, 268), (202, 201), (334, 335), (267, 268), (267, 268), (291, 292), (293, 292)]
def word : Nat → Nat := fun i => (masks0_118[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1120),[7]⟩,
  ⟨(1118,1120),[0, 6, 28]⟩,
  ⟨(1253,1254),[14]⟩,
  ⟨(1628,1632),[38, 45, 51]⟩,
  ⟨(1629,1632),[1, 3, 11]⟩,
  ⟨(1630,1632),[46]⟩,
  ⟨(1631,1632),[4, 26]⟩,
  ⟨(1650,1656),[5]⟩,
  ⟨(1652,1656),[8]⟩,
  ⟨(1654,1656),[30]⟩,
  ⟨(1655,1656),[40]⟩,
  ⟨(1760,1766),[23]⟩,
  ⟨(1787,1790),[19]⟩,
  ⟨(2184,2192),[13]⟩,
  ⟨(2186,2192),[29]⟩,
  ⟨(2189,2192),[47]⟩,
  ⟨(2191,2192),[42]⟩,
  ⟨(2210,2216),[43]⟩,
  ⟨(2211,2216),[9]⟩,
  ⟨(2212,2216),[39, 44, 52]⟩,
  ⟨(2213,2216),[2, 10, 12, 31, 33, 36]⟩,
  ⟨(2215,2216),[27, 32, 34]⟩,
  ⟨(2323,2326),[20]⟩,
  ⟨(2342,2350),[15, 17, 21]⟩,
  ⟨(2344,2350),[18, 22, 24]⟩,
  ⟨(2675,2680),[49]⟩,
  ⟨(2720,2728),[35]⟩,
  ⟨(2723,2728),[41]⟩,
  ⟨(2725,2728),[48, 50]⟩,
  ⟨(2797,2800),[37]⟩,
  ⟨(2855,2862),[25]⟩,
  ⟨(2926,2934),[16]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R100
