module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1236
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 262), (328, 332), (340, 344), (340, 332), (328, 332), (280, 279), (328, 337), (284, 286), (328, 332), (284, 298), (285, 277), (291, 269)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1195),[26]⟩,
  ⟨(1181,1188),[6]⟩,
  ⟨(1207,1243),[0]⟩,
  ⟨(1212,1236),[15]⟩,
  ⟨(1482,1505),[1]⟩,
  ⟨(1501,1524),[2]⟩,
  ⟨(1506,1517),[17]⟩,
  ⟨(1560,1590),[3]⟩,
  ⟨(1565,1571),[13]⟩,
  ⟨(1602,1615),[8]⟩,
  ⟨(1607,1620),[7]⟩,
  ⟨(1608,1631),[22]⟩,
  ⟨(1780,1796),[25]⟩,
  ⟨(1835,1844),[11]⟩,
  ⟨(1849,1850),[5]⟩,
  ⟨(1895,1911),[16]⟩,
  ⟨(2049,2104),[18]⟩,
  ⟨(2109,2123),[4]⟩,
  ⟨(2114,2152),[14]⟩,
  ⟨(2119,2121),[27]⟩,
  ⟨(2133,2135),[20]⟩,
  ⟨(2138,2140),[19, 28]⟩,
  ⟨(2150,2171),[23]⟩,
  ⟨(2420,2464),[10]⟩,
  ⟨(2449,2457),[24]⟩,
  ⟨(2517,2538),[21]⟩,
  ⟨(2518,2519),[12]⟩,
  ⟨(2557,2565),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1236
