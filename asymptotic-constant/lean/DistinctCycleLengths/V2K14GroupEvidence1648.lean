module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1648
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 291), (281, 282), (289, 287), (283, 288), (280, 284), (283, 283), (290, 292), (281, 278), (283, 286), (287, 288), (298, 290), (289, 288)]
def word : Nat → Nat := fun i => (masks0_89[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1129,1139),[14]⟩,
  ⟨(1136,1150),[7]⟩,
  ⟨(1140,1142),[0]⟩,
  ⟨(1140,1150),[3]⟩,
  ⟨(1143,1152),[16]⟩,
  ⟨(1152,1157),[13]⟩,
  ⟨(1699,1713),[21]⟩,
  ⟨(1701,1707),[18]⟩,
  ⟨(1703,1709),[19]⟩,
  ⟨(1704,1716),[4]⟩,
  ⟨(1708,1709),[23]⟩,
  ⟨(1709,1715),[15]⟩,
  ⟨(1709,1716),[8]⟩,
  ⟨(1711,1713),[25]⟩,
  ⟨(1713,1715),[26]⟩,
  ⟨(1716,1721),[12]⟩,
  ⟨(1716,1732),[10]⟩,
  ⟨(1717,1728),[17]⟩,
  ⟨(1719,1726),[1]⟩,
  ⟨(1723,1726),[9]⟩,
  ⟨(1727,1730),[6]⟩,
  ⟨(1733,1736),[2]⟩,
  ⟨(2279,2289),[22]⟩,
  ⟨(2280,2298),[11]⟩,
  ⟨(2283,2284),[24]⟩,
  ⟨(2288,2291),[27]⟩,
  ⟨(2290,2293),[20]⟩,
  ⟨(2291,2294),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1648
