module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1414
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 318), (264, 272), (342, 348), (298, 296), (292, 300), (332, 336), (335, 336), (288, 288), (313, 318), (268, 260), (335, 336), (320, 312)]
def word : Nat → Nat := fun i => (masks0_73[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1198),[16]⟩,
  ⟨(1202,1204),[26]⟩,
  ⟨(1204,1226),[1]⟩,
  ⟨(1206,1216),[3]⟩,
  ⟨(1520,1540),[7]⟩,
  ⟨(1534,1540),[11]⟩,
  ⟨(1570,1586),[9]⟩,
  ⟨(1576,1586),[15]⟩,
  ⟨(1580,1590),[6]⟩,
  ⟨(1588,1590),[25]⟩,
  ⟨(1596,1604),[2]⟩,
  ⟨(1602,1614),[0]⟩,
  ⟨(1818,1822),[18]⟩,
  ⟨(1822,1826),[12]⟩,
  ⟨(1874,1898),[22]⟩,
  ⟨(1882,1898),[5]⟩,
  ⟨(2098,2106),[19]⟩,
  ⟨(2112,2130),[13]⟩,
  ⟨(2122,2144),[23]⟩,
  ⟨(2124,2134),[4]⟩,
  ⟨(2130,2134),[28]⟩,
  ⟨(2136,2144),[27]⟩,
  ⟨(2148,2152),[20]⟩,
  ⟨(2154,2176),[17]⟩,
  ⟨(2446,2448),[14]⟩,
  ⟨(2494,2496),[21]⟩,
  ⟨(2496,2518),[8]⟩,
  ⟨(2550,2580),[24]⟩,
  ⟨(2588,2600),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1414
