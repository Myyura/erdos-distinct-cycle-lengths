module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1030
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(285, 287), (331, 337), (338, 349), (319, 325), (319, 325), (319, 325), (319, 325), (297, 275), (307, 308), (309, 287), (324, 325), (290, 287)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1195,1232),[26]⟩,
  ⟨(1224,1232),[15]⟩,
  ⟨(1224,1242),[6]⟩,
  ⟨(1232,1248),[0]⟩,
  ⟨(1554,1570),[8]⟩,
  ⟨(1568,1594),[7]⟩,
  ⟨(1570,1578),[13]⟩,
  ⟨(1575,1578),[17]⟩,
  ⟨(1578,1599),[1]⟩,
  ⟨(1592,1594),[22]⟩,
  ⟨(1602,1623),[2]⟩,
  ⟨(1616,1623),[3]⟩,
  ⟨(1845,1856),[25]⟩,
  ⟨(1869,1870),[11]⟩,
  ⟨(1894,1898),[5, 16]⟩,
  ⟨(2144,2148),[23]⟩,
  ⟨(2144,2172),[27]⟩,
  ⟨(2149,2172),[20]⟩,
  ⟨(2168,2172),[14]⟩,
  ⟨(2168,2196),[28]⟩,
  ⟨(2172,2173),[4, 18]⟩,
  ⟨(2173,2186),[19]⟩,
  ⟨(2494,2519),[10]⟩,
  ⟨(2508,2519),[24]⟩,
  ⟨(2532,2543),[12]⟩,
  ⟨(2548,2556),[21]⟩,
  ⟨(2576,2619),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1030
