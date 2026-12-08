module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1582
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 308), (298, 305), (326, 301), (316, 324), (312, 304), (296, 307), (314, 319), (327, 315), (305, 311)]
def word : Nat → Nat := fun i => (masks0_20[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1212,1244),[7]⟩,
  ⟨(1224,1245),[0]⟩,
  ⟨(1232,1234),[11]⟩,
  ⟨(1232,1239),[1]⟩,
  ⟨(1232,1256),[2]⟩,
  ⟨(1242,1252),[14]⟩,
  ⟨(1247,1258),[4]⟩,
  ⟨(1250,1251),[9]⟩,
  ⟨(1252,1258),[3]⟩,
  ⟨(1827,1854),[12]⟩,
  ⟨(1852,1853),[8]⟩,
  ⟨(1854,1877),[13]⟩,
  ⟨(1862,1882),[6]⟩,
  ⟨(1866,1872),[10]⟩,
  ⟨(1868,1893),[5]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fff := by decide +kernel
theorem ends0 : part0.all (groupCheck 15 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 15 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1582
