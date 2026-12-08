module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R871
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(286, 285), (279, 280), (275, 275), (305, 304), (275, 275), (275, 275), (275, 275), (275, 275), (275, 275), (286, 285), (286, 285), (275, 275), (275, 275), (286, 285), (286, 285)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1120,1122),[0, 2, 27, 42]⟩,
  ⟨(1154,1156),[28]⟩,
  ⟨(1379,1380),[7]⟩,
  ⟨(1404,1405),[3]⟩,
  ⟨(1670,1672),[1, 26, 41]⟩,
  ⟨(1704,1706),[14, 29]⟩,
  ⟨(1950,1951),[8, 9, 10, 17, 18, 19, 31, 32, 33, 47]⟩,
  ⟨(1974,1977),[4, 5, 6, 21, 22, 23, 35, 36, 37, 43]⟩,
  ⟨(2220,2222),[25, 40]⟩,
  ⟨(2254,2256),[12, 15, 30]⟩,
  ⟨(2520,2523),[20, 34, 48, 49, 50]⟩,
  ⟨(2544,2549),[24, 38, 44, 45, 46]⟩,
  ⟨(2770,2772),[39]⟩,
  ⟨(2804,2806),[11, 13, 16, 51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R871
