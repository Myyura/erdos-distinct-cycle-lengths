module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R456
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(334, 332), (325, 322), (334, 332), (276, 280), (282, 284), (301, 298), (325, 326), (257, 258), (359, 362), (237, 238), (294, 292), (318, 316)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1184),[26]⟩,
  ⟨(1190,1197),[3]⟩,
  ⟨(1230,1235),[1]⟩,
  ⟨(1235,1242),[8]⟩,
  ⟨(1410,1412),[16]⟩,
  ⟨(1438,1440),[18]⟩,
  ⟨(1470,1475),[6]⟩,
  ⟨(1490,1493),[14]⟩,
  ⟨(1526,1529),[25]⟩,
  ⟨(1588,1596),[2]⟩,
  ⟨(1590,1593),[0]⟩,
  ⟨(1628,1632),[7]⟩,
  ⟨(1695,1702),[19]⟩,
  ⟨(1776,1782),[5]⟩,
  ⟨(1898,1901),[22]⟩,
  ⟨(1904,1906),[10]⟩,
  ⟨(2005,2006),[20]⟩,
  ⟨(2074,2080),[12]⟩,
  ⟨(2116,2122),[4]⟩,
  ⟨(2120,2124),[28]⟩,
  ⟨(2121,2122),[27]⟩,
  ⟨(2157,2158),[11]⟩,
  ⟨(2172,2176),[23]⟩,
  ⟨(2195,2198),[9]⟩,
  ⟨(2364,2366),[21]⟩,
  ⟨(2416,2418),[15]⟩,
  ⟨(2434,2439),[17]⟩,
  ⟨(2450,2453),[13]⟩,
  ⟨(2484,2486),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R456
