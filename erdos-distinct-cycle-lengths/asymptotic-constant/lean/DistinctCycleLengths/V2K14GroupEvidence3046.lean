module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3046
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 271), (324, 328), (290, 298), (268, 269), (178, 199), (314, 326), (313, 307), (288, 283), (146, 158), (349, 361)]
def word : Nat → Nat := fun i => (masks0_29[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(906,913),[7]⟩,
  ⟨(951,970),[4]⟩,
  ⟨(1121,1122),[3]⟩,
  ⟨(1252,1309),[1]⟩,
  ⟨(1254,1294),[10]⟩,
  ⟨(1483,1485),[11]⟩,
  ⟨(1497,1525),[0]⟩,
  ⟨(1507,1542),[12]⟩,
  ⟨(1517,1559),[9]⟩,
  ⟨(1541,1586),[2]⟩,
  ⟨(1575,1627),[6]⟩,
  ⟨(1794,1834),[5]⟩,
  ⟨(1840,1877),[13]⟩,
  ⟨(1858,1889),[8]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fff := by decide +kernel
theorem ends0 : part0.all (groupCheck 14 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 14 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3046
