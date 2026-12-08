module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1368
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(340, 336), (290, 292), (342, 344), (323, 320), (313, 312), (278, 280), (325, 328), (263, 264), (303, 304), (317, 320), (286, 288), (295, 296)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1208,1216),[26]⟩,
  ⟨(1227,1236),[3]⟩,
  ⟨(1228,1229),[1]⟩,
  ⟨(1232,1234),[8]⟩,
  ⟨(1425,1432),[25]⟩,
  ⟨(1463,1464),[16]⟩,
  ⟨(1492,1494),[14]⟩,
  ⟨(1501,1512),[6]⟩,
  ⟨(1538,1548),[2]⟩,
  ⟨(1584,1585),[18]⟩,
  ⟨(1615,1616),[0]⟩,
  ⟨(1632,1633),[7]⟩,
  ⟨(1801,1812),[22]⟩,
  ⟨(1836,1837),[10]⟩,
  ⟨(1836,1840),[19]⟩,
  ⟨(1876,1880),[5]⟩,
  ⟨(2082,2084),[23]⟩,
  ⟨(2096,2108),[28]⟩,
  ⟨(2134,2140),[20]⟩,
  ⟨(2145,2152),[12]⟩,
  ⟨(2158,2164),[4]⟩,
  ⟨(2173,2176),[27]⟩,
  ⟨(2176,2180),[11]⟩,
  ⟨(2182,2188),[9]⟩,
  ⟨(2429,2436),[15]⟩,
  ⟨(2439,2444),[21]⟩,
  ⟨(2450,2456),[24]⟩,
  ⟨(2452,2456),[17]⟩,
  ⟨(2484,2488),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1368
