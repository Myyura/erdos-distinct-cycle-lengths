module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1130
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(202, 203), (172, 179), (106, 95), (130, 131), (118, 107), (190, 191), (188, 188), (158, 158), (140, 146)]
def word : Nat → Nat := fun i => (masks0_26[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1036,1050),[12]⟩,
  ⟨(1064,1080),[1]⟩,
  ⟨(1138,1168),[3]⟩,
  ⟨(1150,1156),[0]⟩,
  ⟨(1174,1192),[9]⟩,
  ⟨(1412,1418),[2]⟩,
  ⟨(1436,1452),[8]⟩,
  ⟨(1460,1468),[6]⟩,
  ⟨(1502,1544),[5]⟩,
  ⟨(1616,1632),[11]⟩,
  ⟨(1622,1624),[7]⟩,
  ⟨(1800,1828),[10]⟩,
  ⟨(1884,1888),[13]⟩,
  ⟨(1900,1908),[4]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1130
