module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R939
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 283), (278, 279), (278, 279), (278, 279), (347, 348), (278, 279), (361, 362), (278, 279), (347, 348), (139, 139), (347, 348), (269, 268)]
def word : Nat → Nat := fun i => (masks0_54[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(972,975),[7]⟩,
  ⟨(977,978),[2]⟩,
  ⟨(1103,1105),[0]⟩,
  ⟨(1117,1120),[12]⟩,
  ⟨(1389,1393),[24]⟩,
  ⟨(1408,1411),[3]⟩,
  ⟨(1533,1537),[19]⟩,
  ⟨(1542,1547),[1]⟩,
  ⟨(1663,1665),[6]⟩,
  ⟨(1664,1667),[13]⟩,
  ⟨(1667,1672),[17]⟩,
  ⟨(1672,1675),[23]⟩,
  ⟨(1672,1676),[5]⟩,
  ⟨(1681,1686),[22]⟩,
  ⟨(1686,1690),[8]⟩,
  ⟨(1936,1940),[25]⟩,
  ⟨(1941,1944),[11]⟩,
  ⟨(1950,1954),[16]⟩,
  ⟨(1950,1955),[10]⟩,
  ⟨(1955,1958),[4]⟩,
  ⟨(1959,1965),[15]⟩,
  ⟨(2080,2084),[20]⟩,
  ⟨(2103,2109),[14]⟩,
  ⟨(2214,2219),[18]⟩,
  ⟨(2233,2237),[9]⟩,
  ⟨(2519,2526),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R939
