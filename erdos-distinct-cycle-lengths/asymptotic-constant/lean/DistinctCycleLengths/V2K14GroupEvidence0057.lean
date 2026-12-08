module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R57
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(166, 164), (139, 140), (166, 168), (167, 164), (151, 148), (147, 144), (176, 176), (136, 136), (137, 136), (162, 158), (156, 152), (154, 156)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1208,1218),[8]⟩,
  ⟨(1208,1224),[1]⟩,
  ⟨(1212,1222),[26]⟩,
  ⟨(1220,1228),[3]⟩,
  ⟨(1448,1460),[25]⟩,
  ⟨(1488,1514),[16]⟩,
  ⟨(1496,1510),[14]⟩,
  ⟨(1572,1590),[6]⟩,
  ⟨(1580,1594),[18]⟩,
  ⟨(1582,1584),[2]⟩,
  ⟨(1616,1624),[7]⟩,
  ⟨(1624,1626),[0]⟩,
  ⟨(1800,1802),[22]⟩,
  ⟨(1824,1838),[10]⟩,
  ⟨(1868,1896),[5]⟩,
  ⟨(1876,1892),[19]⟩,
  ⟨(2048,2060),[23]⟩,
  ⟨(2092,2100),[28]⟩,
  ⟨(2132,2144),[27]⟩,
  ⟨(2132,2154),[20]⟩,
  ⟨(2156,2192),[12]⟩,
  ⟨(2164,2188),[11]⟩,
  ⟨(2168,2184),[9]⟩,
  ⟨(2172,2190),[4]⟩,
  ⟨(2448,2470),[24]⟩,
  ⟨(2464,2472),[15]⟩,
  ⟨(2484,2510),[13]⟩,
  ⟨(2492,2512),[21]⟩,
  ⟨(2520,2536),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R57
