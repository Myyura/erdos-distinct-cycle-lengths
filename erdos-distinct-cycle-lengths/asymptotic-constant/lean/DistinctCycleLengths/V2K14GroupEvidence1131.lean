module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1131
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(372, 379), (213, 230), (355, 350), (211, 204), (367, 374), (367, 362), (372, 362), (377, 372), (199, 204)]
def word : Nat → Nat := fun i => (masks0_25[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1098,1106),[11]⟩,
  ⟨(1101,1104),[1]⟩,
  ⟨(1134,1158),[0]⟩,
  ⟨(1142,1159),[6]⟩,
  ⟨(1163,1175),[7]⟩,
  ⟨(1499,1509),[4]⟩,
  ⟨(1506,1508),[12]⟩,
  ⟨(1516,1521),[10]⟩,
  ⟨(1518,1523),[9]⟩,
  ⟨(1528,1559),[2]⟩,
  ⟨(1535,1549),[3]⟩,
  ⟨(1871,1873),[8]⟩,
  ⟨(1892,1895),[5]⟩,
  ⟨(1900,1909),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1131
