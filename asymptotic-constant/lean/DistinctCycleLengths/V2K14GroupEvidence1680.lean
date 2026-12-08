module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1680
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(229, 230), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302)]
def word : Nat → Nat := fun i => (masks1_10[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1433,1438),[1, 3]⟩,
  ⟨(1505,1510),[2, 9, 14, 51, 60, 86]⟩,
  ⟨(1734,1740),[0, 7, 17, 29, 56]⟩,
  ⟨(1806,1812),[18, 25, 37, 57, 83, 91, 106]⟩,
  ⟨(2035,2042),[21, 59]⟩,
  ⟨(2107,2114),[4, 19, 28, 31, 33, 69]⟩,
  ⟨(2336,2344),[6, 16, 52, 84, 90]⟩,
  ⟨(2408,2416),[5, 8, 23, 36, 46, 62, 72, 79]⟩,
  ⟨(2637,2646),[10, 15, 20, 27, 32, 39, 40, 44, 61, 68, 85, 87, 93, 102]⟩,
  ⟨(2709,2718),[11, 41, 58, 65, 76, 92, 94, 101, 103, 108]⟩,
  ⟨(2938,2948),[24, 26, 35, 38, 64, 71, 73, 80, 99, 105, 107]⟩,
  ⟨(3010,3020),[13, 30, 42, 48, 53, 63, 70, 89, 100]⟩,
  ⟨(3239,3250),[12, 34, 49, 55, 74, 77, 82, 97]⟩,
  ⟨(3311,3322),[22, 45, 50, 54, 66, 75, 81, 88]⟩,
  ⟨(3540,3552),[43, 47, 67, 78, 95, 98]⟩,
  ⟨(3612,3624),[96, 104]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 109 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 109 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1680
