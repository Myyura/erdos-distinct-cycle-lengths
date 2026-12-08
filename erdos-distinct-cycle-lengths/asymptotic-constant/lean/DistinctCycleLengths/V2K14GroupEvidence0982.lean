module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R982
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(330, 374), (366, 350), (330, 374), (293, 290), (293, 290), (293, 290), (293, 290), (293, 290), (293, 290), (293, 290), (305, 278), (293, 290), (281, 290), (293, 290), (293, 290)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1438,1477),[18, 44, 50]⟩,
  ⟨(1450,1453),[6, 13, 40]⟩,
  ⟨(1527,1618),[3]⟩,
  ⟨(1551,1606),[15]⟩,
  ⟨(1575,1594),[0, 1, 7, 29]⟩,
  ⟨(1728,1758),[19, 56]⟩,
  ⟨(1740,1758),[8, 31]⟩,
  ⟨(1832,1908),[2, 36]⟩,
  ⟨(1856,1884),[5, 11]⟩,
  ⟨(1872,1880),[16, 43]⟩,
  ⟨(2308,2344),[27, 48]⟩,
  ⟨(2320,2344),[39]⟩,
  ⟨(2418,2476),[22, 53]⟩,
  ⟨(2418,2488),[9, 30]⟩,
  ⟨(2442,2464),[4, 14, 33, 41]⟩,
  ⟨(2452,2466),[17, 23, 46, 51]⟩,
  ⟨(2598,2649),[25]⟩,
  ⟨(2610,2625),[34]⟩,
  ⟨(2699,2778),[12, 35, 42]⟩,
  ⟨(2723,2766),[24, 45, 52]⟩,
  ⟨(2742,2747),[20, 21, 26, 28, 47, 49, 54, 55]⟩,
  ⟨(2747,2754),[10, 32, 37, 38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R982
