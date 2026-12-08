module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R79
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(244, 242), (310, 311), (310, 311), (310, 311), (310, 311), (310, 311), (310, 311), (318, 319), (310, 311), (310, 311), (310, 311), (310, 311)]
def word : Nat → Nat := fun i => (masks0_52[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1175),[3]⟩,
  ⟨(1182,1183),[15]⟩,
  ⟨(1240,1244),[6]⟩,
  ⟨(1248,1252),[23]⟩,
  ⟨(1484,1486),[1, 7]⟩,
  ⟨(1550,1555),[0, 5, 10, 11]⟩,
  ⟨(1558,1563),[17, 22]⟩,
  ⟨(1794,1797),[2, 8]⟩,
  ⟨(1868,1874),[19, 27]⟩,
  ⟨(2104,2108),[4, 14]⟩,
  ⟨(2112,2116),[16, 21, 25, 26]⟩,
  ⟨(2178,2185),[20, 28]⟩,
  ⟨(2414,2419),[13]⟩,
  ⟨(2422,2427),[24]⟩,
  ⟨(2480,2488),[9, 12]⟩,
  ⟨(2488,2496),[18]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R79
