module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1228
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 291), (323, 331), (325, 331), (323, 331), (323, 331), (321, 333), (325, 331), (292, 291), (321, 283), (292, 291), (323, 331), (292, 291)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1226),[26]⟩,
  ⟨(1228,1244),[15]⟩,
  ⟨(1230,1244),[0]⟩,
  ⟨(1232,1244),[6]⟩,
  ⟨(1567,1582),[13]⟩,
  ⟨(1567,1584),[7, 8]⟩,
  ⟨(1567,1586),[22]⟩,
  ⟨(1580,1617),[1]⟩,
  ⟨(1582,1617),[17]⟩,
  ⟨(1584,1617),[2]⟩,
  ⟨(1586,1617),[3]⟩,
  ⟨(1860,1870),[11]⟩,
  ⟨(1860,1874),[25]⟩,
  ⟨(1878,1906),[5, 16]⟩,
  ⟨(2149,2164),[27]⟩,
  ⟨(2149,2166),[14, 23]⟩,
  ⟨(2149,2168),[28]⟩,
  ⟨(2166,2199),[4, 18]⟩,
  ⟨(2168,2199),[19, 20]⟩,
  ⟨(2518,2522),[10]⟩,
  ⟨(2520,2522),[12, 24]⟩,
  ⟨(2526,2568),[21]⟩,
  ⟨(2584,2602),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1228
