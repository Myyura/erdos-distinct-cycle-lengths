module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R404
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (298, 303), (227, 224), (317, 312), (289, 288), (377, 376), (300, 303), (321, 320), (289, 295), (276, 279), (313, 319), (313, 312)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1182),[3]⟩,
  ⟨(1186,1197),[26]⟩,
  ⟨(1204,1214),[1]⟩,
  ⟨(1207,1208),[8]⟩,
  ⟨(1431,1433),[0]⟩,
  ⟨(1437,1438),[7]⟩,
  ⟨(1439,1445),[18]⟩,
  ⟨(1451,1461),[2]⟩,
  ⟨(1579,1589),[6]⟩,
  ⟨(1613,1622),[25]⟩,
  ⟨(1615,1617),[14, 16]⟩,
  ⟨(1786,1790),[5]⟩,
  ⟨(1812,1821),[22]⟩,
  ⟨(1814,1816),[19]⟩,
  ⟨(1834,1845),[10]⟩,
  ⟨(2019,2022),[27]⟩,
  ⟨(2033,2044),[9]⟩,
  ⟨(2037,2052),[28]⟩,
  ⟨(2041,2045),[20]⟩,
  ⟨(2157,2165),[4]⟩,
  ⟨(2161,2172),[11, 12]⟩,
  ⟨(2191,2198),[23]⟩,
  ⟨(2416,2421),[13]⟩,
  ⟨(2420,2429),[24]⟩,
  ⟨(2438,2442),[15]⟩,
  ⟨(2442,2452),[21]⟩,
  ⟨(2470,2472),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R404
