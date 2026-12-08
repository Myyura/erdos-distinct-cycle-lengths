module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R803
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 307), (311, 307), (250, 250), (320, 321), (320, 321), (320, 321), (320, 321), (252, 256), (252, 256), (317, 317), (320, 321), (320, 321), (320, 321), (320, 321), (319, 319)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1452,1453),[0]⟩,
  ⟨(1453,1455),[3, 7, 15]⟩,
  ⟨(1461,1471),[50]⟩,
  ⟨(1463,1473),[6]⟩,
  ⟨(1573,1579),[29]⟩,
  ⟨(1577,1582),[1]⟩,
  ⟨(1596,1599),[44]⟩,
  ⟨(1597,1601),[40]⟩,
  ⟨(1599,1603),[18]⟩,
  ⟨(1600,1605),[13]⟩,
  ⟨(1770,1772),[36, 43]⟩,
  ⟨(1772,1774),[2]⟩,
  ⟨(1773,1776),[5]⟩,
  ⟨(1783,1794),[8]⟩,
  ⟨(1784,1796),[19]⟩,
  ⟨(1896,1901),[16]⟩,
  ⟨(1898,1902),[11]⟩,
  ⟨(1916,1920),[56]⟩,
  ⟨(1917,1922),[31]⟩,
  ⟨(2405,2408),[4]⟩,
  ⟨(2406,2410),[23]⟩,
  ⟨(2409,2412),[30, 51]⟩,
  ⟨(2410,2414),[33, 53]⟩,
  ⟨(2412,2416),[14, 22]⟩,
  ⟨(2413,2418),[9, 17]⟩,
  ⟨(2420,2432),[39]⟩,
  ⟨(2421,2434),[48]⟩,
  ⟨(2534,2538),[46]⟩,
  ⟨(2536,2539),[41]⟩,
  ⟨(2559,2566),[27]⟩,
  ⟨(2722,2725),[37]⟩,
  ⟨(2723,2727),[47]⟩,
  ⟨(2725,2729),[10]⟩,
  ⟨(2726,2731),[21]⟩,
  ⟨(2729,2733),[32, 42, 49, 52]⟩,
  ⟨(2730,2735),[35, 38, 45, 55]⟩,
  ⟨(2732,2737),[12, 20, 24]⟩,
  ⟨(2733,2739),[26]⟩,
  ⟨(2740,2753),[34]⟩,
  ⟨(2744,2759),[25]⟩,
  ⟨(2855,2858),[54]⟩,
  ⟨(2859,2861),[28]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R803
