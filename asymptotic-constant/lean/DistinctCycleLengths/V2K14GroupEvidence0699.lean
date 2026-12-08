module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R699
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(250, 247), (250, 247), (250, 247), (321, 317), (321, 317), (321, 317), (321, 317), (319, 317), (313, 307), (316, 311), (321, 317), (321, 317), (321, 317), (321, 317), (319, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1435,1455),[3, 7]⟩,
  ⟨(1439,1458),[29]⟩,
  ⟨(1443,1459),[0]⟩,
  ⟨(1445,1461),[15]⟩,
  ⟨(1445,1463),[1]⟩,
  ⟨(1569,1590),[50]⟩,
  ⟨(1573,1593),[6]⟩,
  ⟨(1577,1598),[44]⟩,
  ⟨(1579,1600),[40]⟩,
  ⟨(1583,1603),[18]⟩,
  ⟨(1585,1605),[13]⟩,
  ⟨(1746,1771),[36]⟩,
  ⟨(1752,1776),[5]⟩,
  ⟨(1756,1777),[43]⟩,
  ⟨(1760,1780),[2]⟩,
  ⟨(1760,1782),[16]⟩,
  ⟨(1762,1784),[11]⟩,
  ⟨(1890,1914),[8]⟩,
  ⟨(1892,1916),[19]⟩,
  ⟨(1894,1919),[56]⟩,
  ⟨(1896,1921),[31]⟩,
  ⟨(2378,2411),[51]⟩,
  ⟨(2380,2413),[33]⟩,
  ⟨(2384,2414),[4]⟩,
  ⟨(2384,2416),[22]⟩,
  ⟨(2386,2416),[23]⟩,
  ⟨(2386,2418),[9]⟩,
  ⟨(2388,2417),[30]⟩,
  ⟨(2388,2419),[46]⟩,
  ⟨(2390,2419),[53]⟩,
  ⟨(2390,2421),[41]⟩,
  ⟨(2394,2422),[14]⟩,
  ⟨(2396,2424),[17]⟩,
  ⟨(2518,2551),[39]⟩,
  ⟨(2520,2553),[48]⟩,
  ⟨(2534,2566),[27]⟩,
  ⟨(2695,2730),[37]⟩,
  ⟨(2695,2732),[49, 52]⟩,
  ⟨(2697,2732),[47]⟩,
  ⟨(2697,2734),[35, 38]⟩,
  ⟨(2701,2735),[10]⟩,
  ⟨(2701,2737),[20, 24]⟩,
  ⟨(2703,2737),[21]⟩,
  ⟨(2705,2738),[32, 42]⟩,
  ⟨(2705,2740),[54]⟩,
  ⟨(2707,2740),[45, 55]⟩,
  ⟨(2711,2743),[12]⟩,
  ⟨(2711,2745),[28]⟩,
  ⟨(2713,2745),[26]⟩,
  ⟨(2835,2872),[34]⟩,
  ⟨(2843,2879),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R699
