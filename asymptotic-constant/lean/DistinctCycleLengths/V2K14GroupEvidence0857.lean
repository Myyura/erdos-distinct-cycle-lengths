module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R857
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 275), (248, 249), (252, 275), (319, 320), (319, 320), (315, 292), (315, 292), (311, 313), (317, 316), (318, 317), (319, 320), (319, 320), (319, 320), (319, 320), (319, 319)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1445,1448),[0]⟩,
  ⟨(1451,1452),[7]⟩,
  ⟨(1452,1453),[29]⟩,
  ⟨(1453,1456),[1]⟩,
  ⟨(1453,1503),[15]⟩,
  ⟨(1459,1506),[3]⟩,
  ⟨(1540,1586),[44]⟩,
  ⟨(1544,1587),[13]⟩,
  ⟨(1584,1586),[50]⟩,
  ⟨(1585,1588),[6]⟩,
  ⟨(1594,1597),[40]⟩,
  ⟨(1595,1599),[18]⟩,
  ⟨(1763,1766),[43]⟩,
  ⟨(1770,1772),[5]⟩,
  ⟨(1772,1775),[16]⟩,
  ⟨(1772,1776),[11]⟩,
  ⟨(1772,1822),[2]⟩,
  ⟨(1777,1823),[36]⟩,
  ⟨(1852,1896),[8]⟩,
  ⟨(1861,1905),[31]⟩,
  ⟨(1904,1909),[19]⟩,
  ⟨(1913,1916),[56]⟩,
  ⟨(2400,2404),[4]⟩,
  ⟨(2400,2405),[23]⟩,
  ⟨(2401,2403),[30]⟩,
  ⟨(2402,2408),[14]⟩,
  ⟨(2402,2409),[17]⟩,
  ⟨(2407,2408),[51]⟩,
  ⟨(2407,2409),[33]⟩,
  ⟨(2408,2410),[9]⟩,
  ⟨(2409,2412),[46]⟩,
  ⟨(2409,2413),[41]⟩,
  ⟨(2409,2460),[53]⟩,
  ⟨(2416,2465),[22]⟩,
  ⟨(2490,2533),[48]⟩,
  ⟨(2503,2544),[27]⟩,
  ⟨(2541,2545),[39]⟩,
  ⟨(2718,2721),[37]⟩,
  ⟨(2718,2722),[47]⟩,
  ⟨(2719,2724),[10]⟩,
  ⟨(2719,2725),[21]⟩,
  ⟨(2720,2724),[45]⟩,
  ⟨(2720,2725),[32]⟩,
  ⟨(2720,2726),[55]⟩,
  ⟨(2721,2726),[12]⟩,
  ⟨(2721,2729),[26]⟩,
  ⟨(2726,2727),[35]⟩,
  ⟨(2726,2728),[49]⟩,
  ⟨(2726,2729),[38]⟩,
  ⟨(2727,2729),[24]⟩,
  ⟨(2727,2731),[20]⟩,
  ⟨(2728,2732),[54]⟩,
  ⟨(2728,2779),[42]⟩,
  ⟨(2729,2735),[28]⟩,
  ⟨(2734,2782),[52]⟩,
  ⟨(2809,2852),[34]⟩,
  ⟨(2813,2853),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R857
