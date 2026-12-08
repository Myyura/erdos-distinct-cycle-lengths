module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1114
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(180, 182), (106, 113), (192, 182), (106, 113), (168, 182), (186, 188), (186, 182), (180, 182), (118, 101)]
def word : Nat → Nat := fun i => (masks0_25[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1080,1104),[11]⟩,
  ⟨(1092,1104),[1]⟩,
  ⟨(1156,1168),[0]⟩,
  ⟨(1156,1180),[6]⟩,
  ⟨(1156,1192),[7]⟩,
  ⟨(1492,1544),[3]⟩,
  ⟨(1504,1520),[2]⟩,
  ⟨(1516,1532),[10]⟩,
  ⟨(1520,1564),[4]⟩,
  ⟨(1532,1576),[12]⟩,
  ⟨(1540,1556),[9]⟩,
  ⟨(1876,1908),[5]⟩,
  ⟨(1896,1900),[8]⟩,
  ⟨(1896,1912),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1114
