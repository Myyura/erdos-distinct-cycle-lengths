module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R571
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (306, 303), (306, 309), (346, 349), (302, 305), (312, 314), (270, 267), (320, 324), (304, 300), (302, 299), (278, 277), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1205,1206),[22]⟩,
  ⟨(1212,1218),[0]⟩,
  ⟨(1225,1226),[3]⟩,
  ⟨(1230,1231),[9]⟩,
  ⟨(1416,1420),[2]⟩,
  ⟨(1417,1422),[6]⟩,
  ⟨(1460,1464),[28]⟩,
  ⟨(1496,1500),[1]⟩,
  ⟨(1530,1537),[19]⟩,
  ⟨(1563,1570),[7]⟩,
  ⟨(1618,1625),[18]⟩,
  ⟨(1628,1634),[14]⟩,
  ⟨(1802,1808),[25]⟩,
  ⟨(1825,1826),[4]⟩,
  ⟨(1828,1836),[16]⟩,
  ⟨(1838,1839),[10]⟩,
  ⟨(2086,2087),[24]⟩,
  ⟨(2093,2094),[8]⟩,
  ⟨(2094,2096),[12]⟩,
  ⟨(2114,2115),[5]⟩,
  ⟨(2152,2164),[15]⟩,
  ⟨(2156,2158),[27]⟩,
  ⟨(2166,2167),[23]⟩,
  ⟨(2182,2184),[11]⟩,
  ⟨(2402,2408),[26]⟩,
  ⟨(2423,2426),[21]⟩,
  ⟨(2430,2433),[20]⟩,
  ⟨(2436,2444),[17]⟩,
  ⟨(2446,2452),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R571
