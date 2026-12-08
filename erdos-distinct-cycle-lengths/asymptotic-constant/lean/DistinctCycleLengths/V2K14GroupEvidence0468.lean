module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R468
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(336, 336), (277, 279), (346, 344), (328, 329), (258, 261), (294, 292), (320, 320), (339, 343), (277, 273), (254, 252), (334, 332), (342, 340)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1167,1171),[3]⟩,
  ⟨(1188,1190),[26]⟩,
  ⟨(1203,1205),[8]⟩,
  ⟨(1205,1208),[1]⟩,
  ⟨(1536,1544),[6]⟩,
  ⟨(1553,1557),[16]⟩,
  ⟨(1574,1579),[14]⟩,
  ⟨(1580,1586),[25]⟩,
  ⟨(1601,1602),[0]⟩,
  ⟨(1602,1607),[7]⟩,
  ⟨(1603,1604),[18]⟩,
  ⟨(1615,1619),[2]⟩,
  ⟨(1817,1822),[5]⟩,
  ⟨(1841,1845),[19]⟩,
  ⟨(1851,1853),[22]⟩,
  ⟨(1889,1894),[10]⟩,
  ⟨(2059,2065),[12]⟩,
  ⟨(2080,2081),[4]⟩,
  ⟨(2081,2086),[11]⟩,
  ⟨(2123,2124),[23]⟩,
  ⟨(2136,2140),[20]⟩,
  ⟨(2138,2140),[9]⟩,
  ⟨(2149,2152),[27]⟩,
  ⟨(2163,2169),[28]⟩,
  ⟨(2498,2511),[13]⟩,
  ⟨(2501,2504),[24]⟩,
  ⟨(2504,2508),[15]⟩,
  ⟨(2530,2531),[21]⟩,
  ⟨(2636,2639),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R468
