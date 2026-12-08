module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1613
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 283), (285, 288), (281, 282), (260, 261), (315, 316), (327, 333), (306, 301), (305, 301), (305, 319), (342, 345), (330, 330), (307, 313)]
def word : Nat → Nat := fun i => (masks0_71[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1216),[0]⟩,
  ⟨(1207,1217),[1]⟩,
  ⟨(1222,1223),[19]⟩,
  ⟨(1223,1234),[23]⟩,
  ⟨(1428,1429),[15]⟩,
  ⟨(1430,1458),[8]⟩,
  ⟨(1454,1484),[7]⟩,
  ⟨(1521,1527),[3]⟩,
  ⟨(1537,1559),[9]⟩,
  ⟨(1544,1546),[5]⟩,
  ⟨(1609,1628),[27]⟩,
  ⟨(1612,1622),[6]⟩,
  ⟨(1799,1808),[20]⟩,
  ⟨(1809,1824),[22]⟩,
  ⟨(1835,1855),[12]⟩,
  ⟨(1837,1857),[2]⟩,
  ⟨(2067,2080),[16]⟩,
  ⟨(2079,2082),[17]⟩,
  ⟨(2083,2109),[10]⟩,
  ⟨(2132,2159),[26]⟩,
  ⟨(2150,2155),[18]⟩,
  ⟨(2155,2178),[28]⟩,
  ⟨(2156,2185),[25]⟩,
  ⟨(2159,2179),[4]⟩,
  ⟨(2412,2440),[14]⟩,
  ⟨(2421,2445),[11]⟩,
  ⟨(2428,2454),[13]⟩,
  ⟨(2429,2448),[21]⟩,
  ⟨(2446,2465),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1613
