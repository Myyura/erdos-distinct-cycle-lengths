module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2611
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(320, 314), (266, 263), (266, 263), (266, 263), (266, 263), (266, 287), (266, 263), (266, 287), (266, 263), (278, 263), (278, 275), (320, 314), (308, 302), (278, 263), (320, 302), (266, 263), (308, 302), (308, 302)]
def word : Nat → Nat := fun i => (masks1_24[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1130,1148),[2]⟩,
  ⟨(1130,1184),[48]⟩,
  ⟨(1142,1160),[0]⟩,
  ⟨(1142,1172),[13]⟩,
  ⟨(1154,1172),[53]⟩,
  ⟨(1160,1190),[77]⟩,
  ⟨(1668,1692),[1, 54]⟩,
  ⟨(1668,1704),[12]⟩,
  ⟨(1668,1716),[47]⟩,
  ⟨(1692,1716),[29]⟩,
  ⟨(1716,1728),[72]⟩,
  ⟨(1904,1916),[4, 5, 32]⟩,
  ⟨(1904,1928),[25]⟩,
  ⟨(1916,1928),[3, 15, 16, 41, 56]⟩,
  ⟨(1916,1940),[7]⟩,
  ⟨(1928,1940),[14, 65]⟩,
  ⟨(2194,2224),[55]⟩,
  ⟨(2194,2248),[46]⟩,
  ⟨(2206,2248),[11]⟩,
  ⟨(2212,2230),[30]⟩,
  ⟨(2242,2260),[22]⟩,
  ⟨(2254,2260),[71]⟩,
  ⟨(2508,2532),[35]⟩,
  ⟨(2508,2544),[28, 50, 51]⟩,
  ⟨(2520,2544),[6, 33, 34, 44, 59, 79, 80]⟩,
  ⟨(2520,2556),[10, 26, 27, 37, 38, 49, 74, 75, 91]⟩,
  ⟨(2532,2556),[17, 42, 43, 57, 58, 68, 78, 87, 88]⟩,
  ⟨(2532,2568),[8, 9, 36, 61, 62, 73, 82]⟩,
  ⟨(2544,2568),[66, 67, 86]⟩,
  ⟨(2544,2580),[60]⟩,
  ⟨(2732,2780),[64]⟩,
  ⟨(2732,2792),[45]⟩,
  ⟨(2744,2756),[31]⟩,
  ⟨(2756,2780),[23]⟩,
  ⟨(2780,2792),[20, 70]⟩,
  ⟨(3124,3172),[52, 94]⟩,
  ⟨(3136,3172),[81]⟩,
  ⟨(3136,3184),[39, 76, 85, 92, 93]⟩,
  ⟨(3148,3184),[89]⟩,
  ⟨(3148,3196),[63, 83, 84]⟩,
  ⟨(3216,3228),[18]⟩,
  ⟨(3258,3324),[90]⟩,
  ⟨(3282,3312),[24]⟩,
  ⟨(3294,3300),[40]⟩,
  ⟨(3294,3312),[21]⟩,
  ⟨(3306,3324),[19]⟩,
  ⟨(3318,3336),[69]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 95 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 95 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2611
