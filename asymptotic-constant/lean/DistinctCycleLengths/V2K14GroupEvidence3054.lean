module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3054
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(338, 339), (270, 270), (290, 291), (110, 174), (290, 291), (266, 267), (318, 382), (269, 269), (266, 267), (338, 339), (290, 291), (318, 382)]
def word : Nat → Nat := fun i => (masks0_103[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(926,1055),[2]⟩,
  ⟨(966,969),[3]⟩,
  ⟨(1115,1118),[14]⟩,
  ⟨(1116,1119),[6]⟩,
  ⟨(1301,1431),[22]⟩,
  ⟨(1302,1432),[0]⟩,
  ⟨(1461,1591),[13]⟩,
  ⟨(1502,1506),[9]⟩,
  ⟨(1588,1720),[10]⟩,
  ⟨(1591,1722),[18, 25]⟩,
  ⟨(1592,1723),[1, 4]⟩,
  ⟨(1595,1725),[12]⟩,
  ⟨(1651,1655),[20]⟩,
  ⟨(1878,2011),[7, 11]⟩,
  ⟨(1881,2013),[21]⟩,
  ⟨(1882,2014),[5]⟩,
  ⟨(1885,2016),[15, 16]⟩,
  ⟨(1997,2128),[19]⟩,
  ⟨(2037,2042),[24]⟩,
  ⟨(2168,2302),[8]⟩,
  ⟨(2175,2307),[17]⟩,
  ⟨(2383,2515),[23]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3054
