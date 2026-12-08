module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1342
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 280), (296, 310), (284, 286), (254, 268), (326, 328), (313, 325), (312, 313), (280, 305), (311, 291), (304, 306), (344, 346), (326, 308)]
def word : Nat → Nat := fun i => (masks0_40[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1197,1227),[3]⟩,
  ⟨(1202,1226),[0]⟩,
  ⟨(1216,1234),[22]⟩,
  ⟨(1233,1235),[9]⟩,
  ⟨(1412,1445),[18]⟩,
  ⟨(1433,1488),[14]⟩,
  ⟨(1462,1463),[7]⟩,
  ⟨(1490,1515),[19]⟩,
  ⟨(1556,1565),[28]⟩,
  ⟨(1562,1563),[2]⟩,
  ⟨(1568,1577),[1]⟩,
  ⟨(1598,1599),[6]⟩,
  ⟨(1779,1809),[10]⟩,
  ⟨(1787,1811),[25]⟩,
  ⟨(1829,1885),[16]⟩,
  ⟨(1855,1857),[4]⟩,
  ⟨(2068,2069),[11]⟩,
  ⟨(2079,2130),[15]⟩,
  ⟨(2104,2109),[8]⟩,
  ⟨(2139,2142),[27]⟩,
  ⟨(2139,2146),[12]⟩,
  ⟨(2154,2171),[24]⟩,
  ⟨(2160,2185),[23]⟩,
  ⟨(2173,2184),[5]⟩,
  ⟨(2400,2462),[20]⟩,
  ⟨(2403,2431),[17]⟩,
  ⟨(2406,2436),[21]⟩,
  ⟨(2434,2438),[13]⟩,
  ⟨(2441,2445),[26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1342
