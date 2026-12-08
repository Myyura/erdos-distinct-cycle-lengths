module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1593
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(195, 218), (371, 352), (355, 366), (362, 367), (350, 371), (207, 196), (358, 365), (387, 335), (194, 218)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1073,1099),[1]⟩,
  ⟨(1083,1084),[3]⟩,
  ⟨(1094,1173),[0]⟩,
  ⟨(1114,1146),[13]⟩,
  ⟨(1133,1135),[6]⟩,
  ⟨(1467,1514),[9]⟩,
  ⟨(1468,1524),[4]⟩,
  ⟨(1471,1517),[11]⟩,
  ⟨(1472,1510),[8]⟩,
  ⟨(1477,1512),[10]⟩,
  ⟨(1493,1504),[2]⟩,
  ⟨(1839,1870),[7]⟩,
  ⟨(1851,1852),[12]⟩,
  ⟨(1855,1867),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1593
