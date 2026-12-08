module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1009
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(160, 158), (139, 140), (166, 168), (149, 164), (151, 148), (135, 132), (176, 176), (136, 136), (131, 130), (168, 176), (168, 164), (154, 156)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1170,1196),[8]⟩,
  ⟨(1216,1232),[3]⟩,
  ⟨(1220,1236),[1]⟩,
  ⟨(1222,1236),[26]⟩,
  ⟨(1436,1448),[25]⟩,
  ⟨(1438,1460),[14]⟩,
  ⟨(1478,1488),[16]⟩,
  ⟨(1558,1604),[18]⟩,
  ⟨(1564,1592),[7]⟩,
  ⟨(1602,1608),[6]⟩,
  ⟨(1606,1608),[2]⟩,
  ⟨(1612,1614),[0]⟩,
  ⟨(1764,1766),[22]⟩,
  ⟨(1802,1824),[10]⟩,
  ⟨(1868,1912),[19]⟩,
  ⟨(1892,1896),[5]⟩,
  ⟨(2000,2012),[23]⟩,
  ⟨(2116,2152),[11]⟩,
  ⟨(2124,2140),[28]⟩,
  ⟨(2132,2144),[27]⟩,
  ⟨(2154,2192),[20]⟩,
  ⟨(2156,2180),[12]⟩,
  ⟨(2160,2180),[9]⟩,
  ⟨(2166,2172),[4]⟩,
  ⟨(2412,2440),[15]⟩,
  ⟨(2424,2446),[24]⟩,
  ⟨(2462,2496),[13]⟩,
  ⟨(2488,2508),[17]⟩,
  ⟨(2500,2540),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1009
