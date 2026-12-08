module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R737
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (297, 298), (298, 296), (351, 350), (269, 270), (330, 332), (279, 278), (321, 322), (301, 302), (297, 298), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1193,1194),[8]⟩,
  ⟨(1198,1200),[26]⟩,
  ⟨(1206,1208),[1]⟩,
  ⟨(1222,1224),[3]⟩,
  ⟨(1420,1422),[0]⟩,
  ⟨(1480,1482),[2]⟩,
  ⟨(1514,1516),[6]⟩,
  ⟨(1530,1533),[7]⟩,
  ⟨(1560,1564),[25]⟩,
  ⟨(1570,1571),[18]⟩,
  ⟨(1603,1606),[14]⟩,
  ⟨(1607,1610),[16]⟩,
  ⟨(1789,1790),[19]⟩,
  ⟨(1826,1828),[22]⟩,
  ⟨(1834,1836),[5]⟩,
  ⟨(1861,1862),[10]⟩,
  ⟨(2048,2052),[4]⟩,
  ⟨(2062,2064),[27]⟩,
  ⟨(2094,2100),[23]⟩,
  ⟨(2122,2124),[28]⟩,
  ⟨(2130,2131),[9]⟩,
  ⟨(2159,2162),[11]⟩,
  ⟨(2163,2166),[12]⟩,
  ⟨(2169,2170),[20]⟩,
  ⟨(2417,2418),[15]⟩,
  ⟨(2438,2440),[24]⟩,
  ⟨(2457,2458),[21]⟩,
  ⟨(2489,2490),[13]⟩,
  ⟨(2490,2491),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R737
