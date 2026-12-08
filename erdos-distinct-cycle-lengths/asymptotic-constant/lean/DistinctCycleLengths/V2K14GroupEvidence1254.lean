module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1254
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 279), (263, 289), (287, 301), (275, 301), (275, 277), (275, 277), (299, 301), (311, 277), (275, 277), (294, 291), (282, 279), (330, 327), (251, 253), (287, 265), (306, 303)]
def word : Nat → Nat := fun i => (masks0_145[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1107,1146),[14]⟩,
  ⟨(1114,1160),[26]⟩,
  ⟨(1148,1174),[13]⟩,
  ⟨(1158,1167),[0]⟩,
  ⟨(1184,1186),[21]⟩,
  ⟨(1387,1442),[28]⟩,
  ⟨(1394,1411),[3]⟩,
  ⟨(1678,1700),[20]⟩,
  ⟨(1695,1728),[40]⟩,
  ⟨(1700,1729),[12]⟩,
  ⟨(1716,1731),[27]⟩,
  ⟨(1729,1772),[7]⟩,
  ⟨(1927,1955),[17]⟩,
  ⟨(1944,2013),[30]⟩,
  ⟨(1951,1979),[10, 44]⟩,
  ⟨(1963,1967),[2]⟩,
  ⟨(1965,1968),[1]⟩,
  ⟨(1975,2003),[37]⟩,
  ⟨(1979,1999),[15, 42]⟩,
  ⟨(1981,1994),[16]⟩,
  ⟨(1981,2018),[45]⟩,
  ⟨(1982,1993),[24]⟩,
  ⟨(1987,1991),[29]⟩,
  ⟨(2005,2042),[38]⟩,
  ⟨(2011,2015),[4, 31]⟩,
  ⟨(2017,2078),[47]⟩,
  ⟨(2051,2071),[8, 35]⟩,
  ⟨(2053,2066),[9]⟩,
  ⟨(2230,2255),[19]⟩,
  ⟨(2243,2266),[6]⟩,
  ⟨(2258,2293),[39]⟩,
  ⟨(2284,2312),[41]⟩,
  ⟨(2317,2354),[33]⟩,
  ⟨(2532,2595),[49]⟩,
  ⟨(2544,2559),[18]⟩,
  ⟨(2544,2583),[43]⟩,
  ⟨(2568,2583),[11]⟩,
  ⟨(2595,2604),[22]⟩,
  ⟨(2597,2599),[23, 25, 50]⟩,
  ⟨(2616,2655),[36]⟩,
  ⟨(2621,2623),[48]⟩,
  ⟨(2788,2819),[46]⟩,
  ⟨(2798,2818),[5]⟩,
  ⟨(2826,2874),[51]⟩,
  ⟨(2831,2848),[32]⟩,
  ⟨(2910,2934),[34]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1254
