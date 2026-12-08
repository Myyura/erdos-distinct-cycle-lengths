module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2587
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(254, 279), (302, 303), (302, 279), (302, 279), (326, 279), (302, 303), (302, 303), (266, 279), (302, 327), (302, 303), (326, 303), (278, 279), (278, 279), (302, 303), (302, 303), (302, 303), (278, 303), (302, 303)]
def word : Nat → Nat := fun i => (masks1_10[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1450,1491),[51, 60]⟩,
  ⟨(1462,1467),[1, 3, 86]⟩,
  ⟨(1467,1510),[2]⟩,
  ⟨(1510,1515),[9, 14]⟩,
  ⟨(1698,1704),[56]⟩,
  ⟨(1698,1752),[29]⟩,
  ⟨(1722,1812),[83]⟩,
  ⟨(1746,1752),[37, 57]⟩,
  ⟨(1764,1770),[0, 17, 91, 106]⟩,
  ⟨(1770,1812),[7]⟩,
  ⟨(1770,1860),[25]⟩,
  ⟨(1812,1818),[18]⟩,
  ⟨(2001,2006),[59]⟩,
  ⟨(2049,2054),[31]⟩,
  ⟨(2049,2102),[33]⟩,
  ⟨(2054,2097),[69]⟩,
  ⟨(2073,2114),[19, 21]⟩,
  ⟨(2114,2121),[4, 28]⟩,
  ⟨(2304,2308),[52]⟩,
  ⟨(2320,2328),[90]⟩,
  ⟨(2328,2368),[84]⟩,
  ⟨(2352,2356),[62, 72]⟩,
  ⟨(2356,2400),[36, 46, 79]⟩,
  ⟨(2368,2376),[6, 16]⟩,
  ⟨(2376,2416),[5]⟩,
  ⟨(2376,2464),[8]⟩,
  ⟨(2416,2424),[23]⟩,
  ⟨(2607,2610),[32, 39]⟩,
  ⟨(2607,2658),[58]⟩,
  ⟨(2610,2655),[40, 61, 68]⟩,
  ⟨(2622,2631),[85, 93, 102]⟩,
  ⟨(2631,2670),[87, 92, 108]⟩,
  ⟨(2655,2658),[44, 65]⟩,
  ⟨(2655,2706),[76]⟩,
  ⟨(2658,2703),[41]⟩,
  ⟨(2670,2679),[10, 15, 20, 27, 94, 101, 103]⟩,
  ⟨(2679,2766),[11]⟩,
  ⟨(2910,2912),[38, 73]⟩,
  ⟨(2910,2960),[64, 80]⟩,
  ⟨(2910,3008),[30, 48, 63]⟩,
  ⟨(2912,2958),[35, 71]⟩,
  ⟨(2924,2934),[105, 107]⟩,
  ⟨(2934,2972),[99]⟩,
  ⟨(2934,3020),[100]⟩,
  ⟨(2958,2960),[42, 53, 70]⟩,
  ⟨(2972,2982),[24, 89]⟩,
  ⟨(2982,3020),[26]⟩,
  ⟨(3020,3030),[13]⟩,
  ⟨(3213,3214),[49, 55, 74, 82]⟩,
  ⟨(3213,3262),[54, 75]⟩,
  ⟨(3237,3274),[97]⟩,
  ⟨(3237,3322),[88]⟩,
  ⟨(3261,3262),[34, 50, 77, 81]⟩,
  ⟨(3261,3310),[45, 66]⟩,
  ⟨(3285,3322),[12]⟩,
  ⟨(3285,3370),[22]⟩,
  ⟨(3516,3564),[43, 47, 67, 78]⟩,
  ⟨(3528,3540),[95, 98]⟩,
  ⟨(3540,3576),[96, 104]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 109 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 109 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2587
