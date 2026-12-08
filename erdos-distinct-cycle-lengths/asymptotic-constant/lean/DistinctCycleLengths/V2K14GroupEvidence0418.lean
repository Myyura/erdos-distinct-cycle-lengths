module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R418
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 296), (281, 280), (331, 328), (301, 300), (303, 304), (288, 292), (341, 344), (273, 272), (285, 288), (287, 288), (317, 320), (352, 352)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1192),[26]⟩,
  ⟨(1187,1188),[3]⟩,
  ⟨(1196,1200),[1]⟩,
  ⟨(1241,1244),[8]⟩,
  ⟨(1438,1440),[14]⟩,
  ⟨(1482,1488),[16]⟩,
  ⟨(1484,1487),[18]⟩,
  ⟨(1515,1524),[25]⟩,
  ⟨(1553,1556),[7]⟩,
  ⟨(1585,1596),[6]⟩,
  ⟨(1622,1624),[0, 2]⟩,
  ⟨(1799,1804),[22]⟩,
  ⟨(1821,1828),[5]⟩,
  ⟨(1831,1836),[10]⟩,
  ⟨(1857,1860),[19]⟩,
  ⟨(2077,2084),[23]⟩,
  ⟨(2078,2088),[11]⟩,
  ⟨(2092,2093),[20]⟩,
  ⟨(2122,2136),[12]⟩,
  ⟨(2126,2128),[27, 28]⟩,
  ⟨(2147,2156),[4]⟩,
  ⟨(2159,2164),[9]⟩,
  ⟨(2433,2444),[24]⟩,
  ⟨(2447,2452),[21]⟩,
  ⟨(2456,2464),[13]⟩,
  ⟨(2470,2472),[15]⟩,
  ⟨(2498,2504),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R418
