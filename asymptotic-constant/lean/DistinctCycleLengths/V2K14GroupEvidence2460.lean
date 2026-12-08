module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2460
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 229), (276, 301), (300, 313), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (325, 312), (300, 301), (300, 301), (300, 301), (300, 301), (320, 273), (300, 301), (300, 301), (300, 301), (300, 301)]
def word : Nat → Nat := fun i => (masks1_10[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1427,1433),[1]⟩,
  ⟨(1456,1476),[3]⟩,
  ⟨(1488,1545),[51]⟩,
  ⟨(1500,1505),[2, 9, 86]⟩,
  ⟨(1500,1521),[14]⟩,
  ⟨(1516,1525),[60]⟩,
  ⟨(1706,1747),[17]⟩,
  ⟨(1727,1734),[0, 7]⟩,
  ⟨(1746,1751),[29, 56]⟩,
  ⟨(1776,1818),[37, 57]⟩,
  ⟨(1778,1820),[18, 25, 106]⟩,
  ⟨(1800,1806),[83, 91]⟩,
  ⟨(2030,2096),[21]⟩,
  ⟨(2047,2051),[59]⟩,
  ⟨(2076,2119),[31]⟩,
  ⟨(2079,2120),[19, 28]⟩,
  ⟨(2090,2145),[69]⟩,
  ⟨(2101,2130),[4]⟩,
  ⟨(2118,2125),[33]⟩,
  ⟨(2320,2371),[52]⟩,
  ⟨(2327,2336),[84, 90]⟩,
  ⟨(2331,2396),[16]⟩,
  ⟨(2359,2376),[6]⟩,
  ⟨(2391,2445),[46, 79]⟩,
  ⟨(2392,2396),[72]⟩,
  ⟨(2400,2408),[8]⟩,
  ⟨(2401,2431),[5]⟩,
  ⟨(2403,2421),[23]⟩,
  ⟨(2419,2425),[36, 62]⟩,
  ⟨(2609,2647),[20, 27]⟩,
  ⟨(2620,2672),[44, 68]⟩,
  ⟨(2627,2637),[10, 85, 93]⟩,
  ⟨(2632,2696),[15, 102]⟩,
  ⟨(2648,2652),[40, 61]⟩,
  ⟨(2649,2651),[32, 39]⟩,
  ⟨(2660,2676),[87]⟩,
  ⟨(2676,2721),[58, 65]⟩,
  ⟨(2681,2720),[101, 108]⟩,
  ⟨(2692,2745),[76]⟩,
  ⟨(2700,2709),[92]⟩,
  ⟨(2701,2732),[11, 94]⟩,
  ⟨(2704,2721),[103]⟩,
  ⟨(2720,2725),[41]⟩,
  ⟨(2910,2947),[26, 99, 107]⟩,
  ⟨(2921,2972),[71]⟩,
  ⟨(2922,2971),[73, 80]⟩,
  ⟨(2933,2996),[24, 105]⟩,
  ⟨(2949,2952),[35]⟩,
  ⟨(2950,2951),[38, 64]⟩,
  ⟨(2976,3022),[30, 63]⟩,
  ⟨(2982,3020),[100]⟩,
  ⟨(2993,3045),[70]⟩,
  ⟨(2994,2996),[48, 53]⟩,
  ⟨(3001,3033),[13, 89]⟩,
  ⟨(3021,3025),[42]⟩,
  ⟨(3222,3272),[77]⟩,
  ⟨(3223,3271),[49, 55, 74, 82]⟩,
  ⟨(3234,3296),[97]⟩,
  ⟨(3250,3252),[34]⟩,
  ⟨(3262,3276),[12]⟩,
  ⟨(3294,3345),[45]⟩,
  ⟨(3295,3296),[50, 54, 75, 81]⟩,
  ⟨(3301,3334),[88]⟩,
  ⟨(3306,3321),[22]⟩,
  ⟨(3322,3325),[66]⟩,
  ⟨(3523,3572),[47, 78]⟩,
  ⟨(3535,3596),[98]⟩,
  ⟨(3551,3552),[43, 67]⟩,
  ⟨(3563,3576),[95]⟩,
  ⟨(3601,3635),[96]⟩,
  ⟨(3607,3621),[104]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2460
