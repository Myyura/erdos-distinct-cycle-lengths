module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R562
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(288, 290), (288, 290), (287, 290), (296, 294), (288, 290), (286, 288), (288, 290), (280, 282), (288, 291), (288, 290), (288, 286), (288, 290)]
def word : Nat → Nat := fun i => (masks0_88[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1142,1150),[15]⟩,
  ⟨(1149,1154),[1]⟩,
  ⟨(1151,1160),[3]⟩,
  ⟨(1152,1156),[14]⟩,
  ⟨(1152,1157),[13]⟩,
  ⟨(1160,1165),[7]⟩,
  ⟨(1718,1727),[27]⟩,
  ⟨(1719,1728),[17]⟩,
  ⟨(1719,1733),[25]⟩,
  ⟨(1720,1733),[21]⟩,
  ⟨(1725,1730),[16]⟩,
  ⟨(1725,1739),[11]⟩,
  ⟨(1726,1730),[19]⟩,
  ⟨(1726,1734),[5]⟩,
  ⟨(1726,1735),[22]⟩,
  ⟨(1726,1739),[8]⟩,
  ⟨(1727,1736),[18]⟩,
  ⟨(1727,1737),[9]⟩,
  ⟨(1734,1742),[0]⟩,
  ⟨(1735,1740),[2]⟩,
  ⟨(1735,1745),[10]⟩,
  ⟨(1736,1740),[6]⟩,
  ⟨(2293,2307),[23]⟩,
  ⟨(2296,2308),[20]⟩,
  ⟨(2301,2315),[26]⟩,
  ⟨(2303,2313),[24]⟩,
  ⟨(2309,2322),[4]⟩,
  ⟨(2310,2319),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R562
