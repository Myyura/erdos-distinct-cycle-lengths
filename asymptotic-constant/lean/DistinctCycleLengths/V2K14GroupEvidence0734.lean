module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R734
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 298), (308, 306), (297, 298), (308, 306), (297, 298), (297, 298), (308, 306), (297, 298), (308, 306), (297, 298), (297, 298), (297, 298)]
def word : Nat → Nat := fun i => (masks0_60[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1199,1200),[1, 4]⟩,
  ⟨(1208,1210),[12, 14]⟩,
  ⟨(1496,1498),[3, 8, 17, 27]⟩,
  ⟨(1506,1507),[0, 6, 15, 22]⟩,
  ⟨(1793,1796),[16, 19]⟩,
  ⟨(1812,1815),[9, 10]⟩,
  ⟨(2101,2102),[5, 13, 20, 28]⟩,
  ⟨(2110,2112),[2, 11, 18, 24]⟩,
  ⟨(2376,2384),[21]⟩,
  ⟨(2398,2400),[23]⟩,
  ⟨(2408,2409),[25, 26]⟩,
  ⟨(2416,2420),[7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R734
