module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1208
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(127, 128), (159, 148), (147, 154), (131, 132), (147, 148), (161, 168), (155, 156), (151, 152), (155, 156), (151, 152), (163, 164), (171, 172)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1192),[1]⟩,
  ⟨(1208,1216),[8]⟩,
  ⟨(1224,1232),[26]⟩,
  ⟨(1236,1244),[3]⟩,
  ⟨(1414,1436),[18]⟩,
  ⟨(1430,1452),[7]⟩,
  ⟨(1456,1458),[14]⟩,
  ⟨(1494,1516),[0]⟩,
  ⟨(1506,1528),[16]⟩,
  ⟨(1588,1590),[2]⟩,
  ⟨(1602,1624),[6, 25]⟩,
  ⟨(1792,1828),[5]⟩,
  ⟨(1800,1812),[10]⟩,
  ⟨(1812,1824),[19]⟩,
  ⟨(1856,1868),[22]⟩,
  ⟨(2078,2080),[11]⟩,
  ⟨(2098,2100),[20]⟩,
  ⟨(2098,2124),[27]⟩,
  ⟨(2114,2116),[9]⟩,
  ⟨(2126,2152),[12]⟩,
  ⟨(2142,2144),[4, 23]⟩,
  ⟨(2194,2196),[28]⟩,
  ⟨(2408,2416),[21]⟩,
  ⟨(2412,2452),[13, 17, 24]⟩,
  ⟨(2444,2460),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1208
