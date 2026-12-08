module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1388
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 270), (293, 294), (291, 291), (309, 308), (293, 294), (291, 291), (269, 270), (300, 300), (269, 270), (293, 294), (269, 270), (293, 294), (269, 270), (301, 302), (308, 309)]
def word : Nat → Nat := fun i => (masks0_150[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1128),[3, 35]⟩,
  ⟨(1163,1166),[23]⟩,
  ⟨(1168,1170),[28]⟩,
  ⟨(1210,1211),[0]⟩,
  ⟨(1406,1410),[19]⟩,
  ⟨(1439,1441),[1]⟩,
  ⟨(1701,1706),[42]⟩,
  ⟨(1706,1710),[7, 31]⟩,
  ⟨(1748,1751),[4]⟩,
  ⟨(1773,1777),[24]⟩,
  ⟨(1992,1998),[15, 22, 26, 41, 45, 50]⟩,
  ⟨(2000,2003),[14, 18, 21, 40]⟩,
  ⟨(2025,2029),[5, 8, 12, 29, 33, 36]⟩,
  ⟨(2031,2036),[2, 6, 13, 34]⟩,
  ⟨(2244,2250),[10]⟩,
  ⟨(2283,2288),[16]⟩,
  ⟨(2311,2317),[27, 43]⟩,
  ⟨(2330,2333),[32]⟩,
  ⟨(2578,2586),[48]⟩,
  ⟨(2586,2591),[25, 44, 47, 49]⟩,
  ⟨(2611,2617),[38]⟩,
  ⟨(2617,2624),[9, 30, 37, 39]⟩,
  ⟨(2821,2828),[20]⟩,
  ⟨(2849,2857),[46]⟩,
  ⟨(2868,2873),[11]⟩,
  ⟨(2893,2899),[17, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1388
