module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1200
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(347, 321), (296, 302), (324, 318), (328, 348), (261, 241), (333, 336), (280, 278), (320, 316), (341, 340), (236, 237), (312, 312), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1177),[26]⟩,
  ⟨(1176,1216),[1]⟩,
  ⟨(1189,1193),[3]⟩,
  ⟨(1201,1202),[8]⟩,
  ⟨(1430,1484),[0]⟩,
  ⟨(1433,1435),[6]⟩,
  ⟨(1482,1484),[2]⟩,
  ⟨(1540,1555),[18]⟩,
  ⟨(1553,1554),[16]⟩,
  ⟨(1576,1578),[25]⟩,
  ⟨(1605,1620),[7]⟩,
  ⟨(1623,1624),[14]⟩,
  ⟨(1692,1697),[19]⟩,
  ⟨(1765,1813),[5]⟩,
  ⟨(1890,1894),[22]⟩,
  ⟨(1895,1896),[10]⟩,
  ⟨(1987,2025),[4]⟩,
  ⟨(2045,2101),[27]⟩,
  ⟨(2074,2077),[20]⟩,
  ⟨(2091,2092),[12]⟩,
  ⟨(2097,2101),[28]⟩,
  ⟨(2128,2170),[23]⟩,
  ⟨(2139,2142),[9]⟩,
  ⟨(2161,2162),[11]⟩,
  ⟨(2386,2391),[21]⟩,
  ⟨(2411,2414),[15]⟩,
  ⟨(2462,2518),[24]⟩,
  ⟨(2484,2493),[13]⟩,
  ⟨(2501,2516),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1200
