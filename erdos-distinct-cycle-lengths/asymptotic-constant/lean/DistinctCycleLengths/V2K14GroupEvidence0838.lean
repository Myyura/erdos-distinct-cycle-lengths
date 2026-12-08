module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R838
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 296), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (301, 304), (285, 283)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1155,1156),[15]⟩,
  ⟨(1160,1164),[3]⟩,
  ⟨(1166,1169),[6, 13, 14]⟩,
  ⟨(1171,1177),[1]⟩,
  ⟨(1735,1738),[11, 19]⟩,
  ⟨(1740,1746),[22, 25]⟩,
  ⟨(1741,1743),[0, 4]⟩,
  ⟨(1746,1751),[9, 10, 17, 18]⟩,
  ⟨(1751,1759),[23, 27]⟩,
  ⟨(1752,1756),[2, 5]⟩,
  ⟨(1757,1764),[8, 16]⟩,
  ⟨(2315,2320),[7]⟩,
  ⟨(2321,2325),[26]⟩,
  ⟨(2326,2333),[21]⟩,
  ⟨(2332,2338),[24]⟩,
  ⟨(2337,2346),[12, 20]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R838
