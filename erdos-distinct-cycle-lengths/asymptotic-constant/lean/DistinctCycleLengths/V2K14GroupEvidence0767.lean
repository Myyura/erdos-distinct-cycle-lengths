module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R767
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 314), (281, 280), (315, 314), (296, 296), (297, 298), (317, 319), (298, 300), (360, 360), (259, 260), (293, 294), (323, 324), (327, 327)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1179,1181),[8]⟩,
  ⟨(1206,1207),[3]⟩,
  ⟨(1210,1214),[26]⟩,
  ⟨(1214,1216),[1]⟩,
  ⟨(1481,1484),[7]⟩,
  ⟨(1544,1545),[2]⟩,
  ⟨(1550,1553),[0]⟩,
  ⟨(1558,1564),[6]⟩,
  ⟨(1567,1569),[14]⟩,
  ⟨(1577,1578),[18]⟩,
  ⟨(1586,1590),[25]⟩,
  ⟨(1593,1597),[16]⟩,
  ⟨(1799,1801),[10]⟩,
  ⟨(1830,1833),[22]⟩,
  ⟨(1858,1863),[5]⟩,
  ⟨(1871,1875),[19]⟩,
  ⟨(2057,2063),[11]⟩,
  ⟨(2069,2072),[9]⟩,
  ⟨(2083,2091),[12]⟩,
  ⟨(2126,2132),[4]⟩,
  ⟨(2154,2158),[23]⟩,
  ⟨(2158,2159),[28]⟩,
  ⟨(2164,2167),[27]⟩,
  ⟨(2165,2166),[20]⟩,
  ⟨(2443,2448),[13]⟩,
  ⟨(2482,2489),[24]⟩,
  ⟨(2491,2494),[15]⟩,
  ⟨(2491,2495),[21]⟩,
  ⟨(2549,2554),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R767
