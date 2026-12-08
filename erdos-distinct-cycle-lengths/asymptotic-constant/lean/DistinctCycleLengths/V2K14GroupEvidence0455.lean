module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R455
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(338, 336), (331, 328), (338, 336), (268, 272), (278, 280), (307, 304), (323, 324), (255, 256), (353, 356), (235, 236), (298, 296), (322, 320)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1166,1172),[26]⟩,
  ⟨(1204,1211),[3]⟩,
  ⟨(1221,1228),[8]⟩,
  ⟨(1240,1245),[1]⟩,
  ⟨(1406,1408),[16]⟩,
  ⟨(1434,1436),[18]⟩,
  ⟨(1480,1485),[6]⟩,
  ⟨(1496,1499),[14]⟩,
  ⟨(1532,1535),[25]⟩,
  ⟨(1596,1599),[0]⟩,
  ⟨(1604,1612),[2]⟩,
  ⟨(1620,1624),[7]⟩,
  ⟨(1681,1688),[19]⟩,
  ⟨(1788,1794),[5]⟩,
  ⟨(1904,1907),[22]⟩,
  ⟨(1908,1910),[10]⟩,
  ⟨(2003,2004),[20]⟩,
  ⟨(2062,2068),[12]⟩,
  ⟨(2119,2120),[27]⟩,
  ⟨(2128,2132),[28]⟩,
  ⟨(2128,2134),[4]⟩,
  ⟨(2155,2156),[11]⟩,
  ⟨(2180,2184),[23]⟩,
  ⟨(2189,2192),[9]⟩,
  ⟨(2368,2370),[21]⟩,
  ⟨(2420,2422),[15]⟩,
  ⟨(2444,2449),[17]⟩,
  ⟨(2456,2459),[13]⟩,
  ⟨(2488,2490),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R455
