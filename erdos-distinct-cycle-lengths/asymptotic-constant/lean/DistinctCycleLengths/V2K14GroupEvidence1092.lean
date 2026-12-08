module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1092
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 247), (306, 307), (318, 307), (234, 232), (303, 280), (305, 318), (317, 318), (317, 318), (317, 318), (317, 318), (305, 318), (317, 318), (317, 318), (317, 318), (317, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1408,1422),[29]⟩,
  ⟨(1420,1422),[15]⟩,
  ⟨(1466,1476),[18]⟩,
  ⟨(1466,1488),[40]⟩,
  ⟨(1470,1489),[1]⟩,
  ⟨(1470,1501),[3]⟩,
  ⟨(1561,1590),[44]⟩,
  ⟨(1563,1568),[7]⟩,
  ⟨(1568,1575),[0]⟩,
  ⟨(1573,1590),[13, 50]⟩,
  ⟨(1585,1590),[6]⟩,
  ⟨(1725,1740),[16]⟩,
  ⟨(1740,1749),[36]⟩,
  ⟨(1784,1793),[19, 31]⟩,
  ⟨(1788,1794),[11]⟩,
  ⟨(1788,1818),[2]⟩,
  ⟨(1868,1886),[43]⟩,
  ⟨(1886,1892),[5]⟩,
  ⟨(1890,1908),[8, 56]⟩,
  ⟨(2347,2376),[23]⟩,
  ⟨(2371,2376),[22, 30, 41]⟩,
  ⟨(2398,2417),[17, 33]⟩,
  ⟨(2415,2420),[27]⟩,
  ⟨(2416,2424),[46]⟩,
  ⟨(2420,2439),[39]⟩,
  ⟨(2424,2440),[4, 9, 53]⟩,
  ⟨(2512,2544),[48]⟩,
  ⟨(2514,2522),[14, 51]⟩,
  ⟨(2664,2694),[28]⟩,
  ⟨(2676,2694),[21, 24]⟩,
  ⟨(2688,2694),[35, 37]⟩,
  ⟨(2694,2700),[42]⟩,
  ⟨(2716,2722),[26]⟩,
  ⟨(2716,2734),[20, 32]⟩,
  ⟨(2716,2746),[38]⟩,
  ⟨(2732,2738),[25]⟩,
  ⟨(2733,2742),[47]⟩,
  ⟨(2738,2744),[34]⟩,
  ⟨(2742,2745),[10, 45, 54]⟩,
  ⟨(2742,2757),[12, 52]⟩,
  ⟨(2819,2840),[49]⟩,
  ⟨(2831,2840),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1092
