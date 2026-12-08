module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R932
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 298), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (296, 295), (298, 298), (281, 282), (281, 282), (298, 298), (298, 298)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1156,1157),[28, 42]⟩,
  ⟨(1158,1160),[0, 2, 27]⟩,
  ⟨(1405,1410),[3, 7]⟩,
  ⟨(1718,1721),[29, 41]⟩,
  ⟨(1720,1724),[1, 14, 26]⟩,
  ⟨(1999,2003),[31, 32, 33, 35, 36, 37, 43, 47]⟩,
  ⟨(2001,2006),[4, 5, 6, 8, 9, 10, 17, 18, 19, 21, 22, 23]⟩,
  ⟨(2280,2285),[30, 40]⟩,
  ⟨(2282,2288),[12, 15, 25]⟩,
  ⟨(2595,2599),[34, 38, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2597,2602),[20, 24]⟩,
  ⟨(2842,2849),[39, 51]⟩,
  ⟨(2844,2852),[11, 13, 16]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R932
