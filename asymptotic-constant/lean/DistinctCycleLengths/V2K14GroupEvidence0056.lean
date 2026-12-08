module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R56
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(139, 140), (152, 152), (148, 148), (165, 164), (145, 144), (177, 174), (172, 176), (164, 160), (139, 138), (136, 132), (158, 156), (170, 174)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1188),[1]⟩,
  ⟨(1212,1222),[26]⟩,
  ⟨(1212,1226),[3]⟩,
  ⟨(1238,1240),[8]⟩,
  ⟨(1488,1504),[18]⟩,
  ⟨(1526,1532),[7]⟩,
  ⟨(1548,1564),[0]⟩,
  ⟨(1580,1594),[14]⟩,
  ⟨(1596,1618),[16]⟩,
  ⟨(1600,1612),[2]⟩,
  ⟨(1604,1616),[25]⟩,
  ⟨(1624,1626),[6]⟩,
  ⟨(1788,1806),[5]⟩,
  ⟨(1846,1848),[10]⟩,
  ⟨(1896,1904),[22]⟩,
  ⟨(1900,1904),[19]⟩,
  ⟨(2072,2082),[27]⟩,
  ⟨(2112,2136),[20]⟩,
  ⟨(2120,2134),[28]⟩,
  ⟨(2152,2160),[11]⟩,
  ⟨(2156,2158),[9]⟩,
  ⟨(2164,2172),[23]⟩,
  ⟨(2168,2184),[12]⟩,
  ⟨(2182,2184),[4]⟩,
  ⟨(2452,2464),[13]⟩,
  ⟨(2472,2484),[24]⟩,
  ⟨(2508,2512),[21]⟩,
  ⟨(2584,2586),[15, 17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R56
