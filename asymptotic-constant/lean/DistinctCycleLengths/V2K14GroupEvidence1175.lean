module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1175
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 308), (294, 282), (331, 337), (360, 364), (261, 271), (313, 304), (264, 266), (344, 346), (365, 342), (272, 261), (312, 338), (267, 261)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1179,1199),[1]⟩,
  ⟨(1184,1210),[3]⟩,
  ⟨(1215,1245),[26]⟩,
  ⟨(1238,1253),[8]⟩,
  ⟨(1428,1430),[6]⟩,
  ⟨(1435,1443),[0]⟩,
  ⟨(1468,1484),[2]⟩,
  ⟨(1590,1623),[16]⟩,
  ⟨(1591,1601),[25]⟩,
  ⟨(1604,1623),[14]⟩,
  ⟨(1616,1619),[18]⟩,
  ⟨(1617,1632),[7]⟩,
  ⟨(1768,1769),[19]⟩,
  ⟨(1801,1819),[5]⟩,
  ⟨(1877,1911),[22]⟩,
  ⟨(1895,1910),[10]⟩,
  ⟨(1953,1983),[4]⟩,
  ⟨(2114,2156),[23]⟩,
  ⟨(2126,2152),[27]⟩,
  ⟨(2127,2180),[11]⟩,
  ⟨(2146,2147),[12]⟩,
  ⟨(2167,2185),[28]⟩,
  ⟨(2174,2199),[20]⟩,
  ⟨(2187,2200),[9]⟩,
  ⟨(2425,2426),[21]⟩,
  ⟨(2431,2434),[15]⟩,
  ⟨(2502,2512),[24]⟩,
  ⟨(2503,2524),[17]⟩,
  ⟨(2515,2532),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1175
