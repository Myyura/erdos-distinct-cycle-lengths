module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1213
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(354, 350), (354, 350), (354, 350), (293, 290), (293, 290), (281, 302), (293, 290), (293, 290), (293, 290), (293, 290), (293, 290), (281, 278), (281, 302), (293, 290), (281, 278)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1429,1462),[13]⟩,
  ⟨(1438,1453),[18, 50]⟩,
  ⟨(1441,1450),[6, 40, 44]⟩,
  ⟨(1558,1575),[0]⟩,
  ⟨(1563,1570),[7]⟩,
  ⟨(1570,1587),[1, 15]⟩,
  ⟨(1575,1582),[3, 29]⟩,
  ⟨(1722,1728),[8, 56]⟩,
  ⟨(1746,1752),[19, 31]⟩,
  ⟨(1844,1872),[11]⟩,
  ⟨(1848,1868),[2, 16, 36]⟩,
  ⟨(1868,1872),[5, 43]⟩,
  ⟨(2296,2320),[27, 39]⟩,
  ⟨(2320,2344),[48]⟩,
  ⟨(2416,2442),[51]⟩,
  ⟨(2418,2440),[14]⟩,
  ⟨(2440,2442),[4, 9, 22, 23, 30, 41, 46, 53]⟩,
  ⟨(2440,2466),[17]⟩,
  ⟨(2442,2464),[33]⟩,
  ⟨(2601,2622),[34]⟩,
  ⟨(2610,2613),[25]⟩,
  ⟨(2706,2735),[37, 52]⟩,
  ⟨(2711,2730),[12, 28]⟩,
  ⟨(2718,2723),[10, 24, 42, 54]⟩,
  ⟨(2718,2747),[38]⟩,
  ⟨(2723,2742),[26, 49]⟩,
  ⟨(2730,2735),[20, 32, 55]⟩,
  ⟨(2735,2754),[35, 47]⟩,
  ⟨(2742,2747),[21, 45]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1213
