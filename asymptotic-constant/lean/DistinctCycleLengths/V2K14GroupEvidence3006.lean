module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3006
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (298, 299), (306, 307), (298, 299), (298, 299), (306, 307), (298, 299), (298, 299), (314, 311), (298, 299), (298, 299), (298, 299), (290, 295), (298, 299), (298, 299), (266, 275), (298, 299), (298, 299)]
def word : Nat → Nat := fun i => (masks1_21[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1458,1471),[63]⟩,
  ⟨(1466,1479),[33]⟩,
  ⟨(1482,1491),[51]⟩,
  ⟨(1490,1495),[6]⟩,
  ⟨(1498,1503),[0, 14, 56]⟩,
  ⟨(1514,1515),[1]⟩,
  ⟨(1756,1770),[12]⟩,
  ⟨(1764,1778),[62]⟩,
  ⟨(1772,1782),[24]⟩,
  ⟨(1780,1790),[2, 96]⟩,
  ⟨(1788,1798),[50]⟩,
  ⟨(1796,1802),[20, 64, 85]⟩,
  ⟨(1796,1806),[28]⟩,
  ⟨(1804,1806),[15]⟩,
  ⟨(1820,1822),[58]⟩,
  ⟨(2046,2065),[49]⟩,
  ⟨(2054,2069),[4]⟩,
  ⟨(2078,2089),[10]⟩,
  ⟨(2086,2093),[65]⟩,
  ⟨(2086,2097),[3, 29, 42, 83]⟩,
  ⟨(2344,2364),[107]⟩,
  ⟨(2352,2372),[35]⟩,
  ⟨(2360,2376),[5]⟩,
  ⟨(2368,2384),[32, 47]⟩,
  ⟨(2376,2388),[43, 61]⟩,
  ⟨(2384,2392),[57]⟩,
  ⟨(2384,2396),[37]⟩,
  ⟨(2392,2400),[7]⟩,
  ⟨(2400,2408),[71]⟩,
  ⟨(2408,2412),[8, 79]⟩,
  ⟨(2650,2671),[108]⟩,
  ⟨(2658,2675),[13, 26, 70]⟩,
  ⟨(2658,2679),[89]⟩,
  ⟨(2666,2679),[16, 76]⟩,
  ⟨(2666,2683),[53]⟩,
  ⟨(2674,2687),[25, 103]⟩,
  ⟨(2682,2695),[60, 97]⟩,
  ⟨(2690,2699),[39]⟩,
  ⟨(2690,2703),[36]⟩,
  ⟨(2698,2703),[22, 80]⟩,
  ⟨(2698,2707),[21, 30, 77, 86, 98]⟩,
  ⟨(2706,2711),[59, 73]⟩,
  ⟨(2714,2719),[66]⟩,
  ⟨(2940,2962),[55]⟩,
  ⟨(2948,2970),[48, 88, 102]⟩,
  ⟨(2956,2974),[18, 93]⟩,
  ⟨(2964,2982),[82]⟩,
  ⟨(2972,2986),[17, 75]⟩,
  ⟨(2972,2990),[52]⟩,
  ⟨(2980,2994),[11, 68, 90]⟩,
  ⟨(2988,2998),[31, 78]⟩,
  ⟨(2988,3002),[84]⟩,
  ⟨(2996,3006),[38, 104]⟩,
  ⟨(3004,3010),[67]⟩,
  ⟨(3004,3014),[44]⟩,
  ⟨(3238,3261),[101]⟩,
  ⟨(3246,3269),[41, 54, 94]⟩,
  ⟨(3254,3273),[87]⟩,
  ⟨(3254,3277),[34]⟩,
  ⟨(3262,3281),[19, 40, 105]⟩,
  ⟨(3270,3285),[69]⟩,
  ⟨(3270,3289),[46, 100]⟩,
  ⟨(3286,3297),[72]⟩,
  ⟨(3286,3301),[91]⟩,
  ⟨(3294,3305),[45]⟩,
  ⟨(3310,3317),[9]⟩,
  ⟨(3552,3576),[95]⟩,
  ⟨(3560,3576),[81]⟩,
  ⟨(3560,3580),[27]⟩,
  ⟨(3568,3588),[106]⟩,
  ⟨(3592,3600),[74]⟩,
  ⟨(3592,3604),[92]⟩,
  ⟨(3600,3608),[23]⟩,
  ⟨(3600,3612),[99]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3006
