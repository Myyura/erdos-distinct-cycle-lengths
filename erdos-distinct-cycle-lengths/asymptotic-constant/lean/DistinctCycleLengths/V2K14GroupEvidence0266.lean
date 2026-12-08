module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R266
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 343), (281, 282), (270, 269), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (265, 263), (371, 373), (281, 282), (281, 282)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1128),[1, 15]⟩,
  ⟨(1157,1158),[6]⟩,
  ⟨(1185,1189),[14]⟩,
  ⟨(1198,1200),[13]⟩,
  ⟨(1203,1206),[3]⟩,
  ⟨(1659,1660),[9, 22, 23]⟩,
  ⟨(1686,1692),[17]⟩,
  ⟨(1720,1721),[8]⟩,
  ⟨(1747,1753),[0, 2, 16]⟩,
  ⟨(1760,1764),[11, 25, 27]⟩,
  ⟨(1765,1770),[19]⟩,
  ⟨(1821,1825),[10]⟩,
  ⟨(1826,1831),[4, 5, 18]⟩,
  ⟨(2221,2224),[7]⟩,
  ⟨(2282,2285),[24]⟩,
  ⟨(2327,2334),[21]⟩,
  ⟨(2383,2389),[12, 26]⟩,
  ⟨(2388,2395),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R266
