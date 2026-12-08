module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R602
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(319, 320), (343, 344), (258, 258), (332, 332), (324, 324), (291, 292), (300, 300), (290, 290), (311, 312), (295, 296), (308, 308), (304, 304)]
def word : Nat → Nat := fun i => (masks0_44[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1194),[22]⟩,
  ⟨(1205,1206),[0]⟩,
  ⟨(1217,1218),[1]⟩,
  ⟨(1241,1242),[19]⟩,
  ⟨(1495,1498),[5]⟩,
  ⟨(1498,1500),[6]⟩,
  ⟨(1508,1510),[28]⟩,
  ⟨(1516,1518),[8]⟩,
  ⟨(1567,1570),[15]⟩,
  ⟨(1579,1580),[10]⟩,
  ⟨(1580,1584),[3]⟩,
  ⟨(1597,1600),[7]⟩,
  ⟨(1794,1796),[20]⟩,
  ⟨(1797,1800),[23]⟩,
  ⟨(1853,1856),[11]⟩,
  ⟨(1906,1908),[2]⟩,
  ⟨(2086,2088),[16]⟩,
  ⟨(2099,2102),[4]⟩,
  ⟨(2105,2108),[27]⟩,
  ⟨(2109,2112),[26]⟩,
  ⟨(2146,2148),[17]⟩,
  ⟨(2149,2150),[18]⟩,
  ⟨(2176,2178),[9]⟩,
  ⟨(2190,2194),[25]⟩,
  ⟨(2406,2410),[13]⟩,
  ⟨(2458,2462),[12]⟩,
  ⟨(2483,2486),[21]⟩,
  ⟨(2495,2500),[14]⟩,
  ⟨(2498,2502),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R602
