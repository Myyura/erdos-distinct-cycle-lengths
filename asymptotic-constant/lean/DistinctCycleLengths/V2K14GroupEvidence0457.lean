module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R457
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(335, 332), (326, 322), (335, 332), (274, 280), (281, 284), (302, 298), (324, 326), (256, 258), (357, 362), (236, 238), (295, 292), (319, 316)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1173,1184),[26]⟩,
  ⟨(1190,1199),[3]⟩,
  ⟨(1230,1237),[1]⟩,
  ⟨(1231,1242),[8]⟩,
  ⟨(1408,1412),[16]⟩,
  ⟨(1436,1440),[18]⟩,
  ⟨(1470,1476),[6]⟩,
  ⟨(1490,1493),[14]⟩,
  ⟨(1526,1529),[25]⟩,
  ⟨(1588,1599),[2]⟩,
  ⟨(1590,1594),[0]⟩,
  ⟨(1625,1632),[7]⟩,
  ⟨(1690,1702),[19]⟩,
  ⟨(1776,1784),[5]⟩,
  ⟨(1898,1900),[22]⟩,
  ⟨(1904,1906),[10]⟩,
  ⟨(2003,2006),[20]⟩,
  ⟨(2069,2080),[12]⟩,
  ⟨(2116,2123),[4]⟩,
  ⟨(2119,2122),[27]⟩,
  ⟨(2120,2124),[28]⟩,
  ⟨(2154,2158),[11]⟩,
  ⟨(2172,2176),[23]⟩,
  ⟨(2192,2198),[9]⟩,
  ⟨(2364,2365),[21]⟩,
  ⟨(2416,2417),[15]⟩,
  ⟨(2434,2440),[17]⟩,
  ⟨(2450,2453),[13]⟩,
  ⟨(2484,2485),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R457
