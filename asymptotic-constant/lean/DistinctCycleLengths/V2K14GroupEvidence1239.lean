module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1239
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(241, 236), (353, 379), (361, 353), (365, 365), (367, 367), (197, 218), (377, 360), (365, 367), (208, 203)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1091,1092),[3]⟩,
  ⟨(1097,1099),[1]⟩,
  ⟨(1147,1148),[13]⟩,
  ⟨(1156,1198),[6]⟩,
  ⟨(1159,1177),[0]⟩,
  ⟨(1484,1520),[9]⟩,
  ⟨(1513,1514),[11]⟩,
  ⟨(1523,1567),[8]⟩,
  ⟨(1524,1540),[2]⟩,
  ⟨(1532,1541),[10]⟩,
  ⟨(1545,1546),[4]⟩,
  ⟨(1851,1885),[7]⟩,
  ⟨(1901,1908),[12]⟩,
  ⟨(1909,1910),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1239
