module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1446
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(370, 363), (209, 206), (388, 385), (214, 206), (347, 351), (363, 360), (394, 386), (343, 354), (230, 227)]
def word : Nat → Nat := fun i => (masks0_25[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1097,1104),[11]⟩,
  ⟨(1101,1102),[1]⟩,
  ⟨(1135,1156),[7]⟩,
  ⟨(1169,1174),[0]⟩,
  ⟨(1173,1181),[6]⟩,
  ⟨(1497,1498),[10]⟩,
  ⟨(1499,1501),[2]⟩,
  ⟨(1511,1517),[9]⟩,
  ⟨(1512,1534),[3]⟩,
  ⟨(1564,1584),[12]⟩,
  ⟨(1567,1596),[4]⟩,
  ⟨(1888,1895),[5]⟩,
  ⟨(1892,1912),[8]⟩,
  ⟨(1896,1909),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1446
