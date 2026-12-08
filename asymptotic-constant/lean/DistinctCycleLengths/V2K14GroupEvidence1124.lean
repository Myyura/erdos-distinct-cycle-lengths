module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1124
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 144), (341, 354), (339, 344), (334, 344), (339, 344), (268, 260), (268, 272), (263, 277), (280, 260), (284, 288), (295, 298), (280, 248), (263, 267), (284, 288), (284, 288)]
def word : Nat → Nat := fun i => (masks0_138[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(957,976),[26]⟩,
  ⟨(964,986),[0]⟩,
  ⟨(1101,1122),[25]⟩,
  ⟨(1104,1108),[2]⟩,
  ⟨(1122,1123),[38]⟩,
  ⟨(1500,1518),[1]⟩,
  ⟨(1511,1523),[14]⟩,
  ⟨(1626,1629),[7]⟩,
  ⟨(1628,1654),[37]⟩,
  ⟨(1629,1633),[3]⟩,
  ⟨(1633,1658),[24]⟩,
  ⟨(1906,1944),[15]⟩,
  ⟨(1907,1915),[4]⟩,
  ⟨(1910,1943),[19]⟩,
  ⟨(1912,1915),[9]⟩,
  ⟨(1912,1917),[27]⟩,
  ⟨(1912,1927),[8]⟩,
  ⟨(1915,1917),[31]⟩,
  ⟨(1915,1919),[5]⟩,
  ⟨(2028,2043),[13]⟩,
  ⟨(2043,2054),[23]⟩,
  ⟨(2160,2190),[36]⟩,
  ⟨(2188,2222),[16]⟩,
  ⟨(2188,2234),[17]⟩,
  ⟨(2193,2194),[10]⟩,
  ⟨(2194,2195),[28]⟩,
  ⟨(2194,2207),[29]⟩,
  ⟨(2195,2232),[39]⟩,
  ⟨(2196,2229),[21]⟩,
  ⟨(2198,2222),[43]⟩,
  ⟨(2201,2203),[33]⟩,
  ⟨(2201,2215),[32]⟩,
  ⟨(2201,2217),[6]⟩,
  ⟨(2208,2229),[20]⟩,
  ⟨(2474,2511),[22]⟩,
  ⟨(2474,2532),[18]⟩,
  ⟨(2477,2510),[40]⟩,
  ⟨(2477,2522),[41]⟩,
  ⟨(2480,2505),[30]⟩,
  ⟨(2481,2483),[34]⟩,
  ⟨(2484,2508),[45]⟩,
  ⟨(2496,2508),[44]⟩,
  ⟨(2560,2579),[12]⟩,
  ⟨(2570,2586),[35]⟩,
  ⟨(2762,2790),[46]⟩,
  ⟨(2763,2820),[42]⟩,
  ⟨(2970,2975),[11]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1124
