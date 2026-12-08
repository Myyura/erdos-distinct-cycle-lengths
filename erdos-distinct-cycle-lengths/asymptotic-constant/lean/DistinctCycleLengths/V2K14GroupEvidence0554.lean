module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R554
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (299, 300), (296, 295), (338, 339), (272, 272), (333, 334), (281, 281), (323, 324), (302, 303), (299, 300), (268, 268), (278, 278)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1149,1150),[0]⟩,
  ⟨(1193,1195),[7]⟩,
  ⟨(1202,1205),[26]⟩,
  ⟨(1205,1207),[16]⟩,
  ⟨(1209,1211),[1]⟩,
  ⟨(1227,1229),[3]⟩,
  ⟨(1724,1725),[10]⟩,
  ⟨(1726,1728),[9]⟩,
  ⟨(1751,1752),[2]⟩,
  ⟨(1761,1764),[13]⟩,
  ⟨(1766,1768),[19]⟩,
  ⟨(1785,1788),[4]⟩,
  ⟨(1788,1791),[6]⟩,
  ⟨(1791,1794),[18]⟩,
  ⟨(1796,1798),[25]⟩,
  ⟨(1799,1800),[8]⟩,
  ⟨(1831,1834),[22]⟩,
  ⟨(1833,1837),[21]⟩,
  ⟨(1836,1840),[23]⟩,
  ⟨(1838,1840),[5]⟩,
  ⟨(1841,1843),[17]⟩,
  ⟨(1878,1882),[14]⟩,
  ⟨(2324,2327),[20]⟩,
  ⟨(2355,2357),[12]⟩,
  ⟨(2397,2401),[27]⟩,
  ⟨(2420,2423),[15]⟩,
  ⟨(2434,2439),[11]⟩,
  ⟨(2442,2445),[24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R554
