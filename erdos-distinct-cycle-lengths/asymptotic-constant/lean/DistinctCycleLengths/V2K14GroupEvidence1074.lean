module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1074
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(234, 181), (349, 374), (385, 361), (380, 367), (361, 362), (230, 216), (351, 351), (344, 357), (193, 217)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1085,1086),[1, 3]⟩,
  ⟨(1118,1141),[13]⟩,
  ⟨(1121,1173),[0]⟩,
  ⟨(1138,1193),[6]⟩,
  ⟨(1476,1580),[10]⟩,
  ⟨(1483,1536),[2]⟩,
  ⟨(1485,1488),[4]⟩,
  ⟨(1490,1518),[8]⟩,
  ⟨(1501,1525),[9]⟩,
  ⟨(1513,1515),[11]⟩,
  ⟨(1828,1905),[12]⟩,
  ⟨(1847,1851),[5]⟩,
  ⟨(1897,1898),[7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1074
