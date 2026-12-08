module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1529
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 295), (282, 285), (283, 275), (278, 286), (288, 278), (285, 285), (285, 280), (285, 281), (285, 279), (295, 298), (299, 295), (281, 282), (287, 278), (290, 301), (292, 299)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1147,1158),[0]⟩,
  ⟨(1150,1164),[28]⟩,
  ⟨(1152,1159),[2]⟩,
  ⟨(1156,1157),[27]⟩,
  ⟨(1159,1164),[42]⟩,
  ⟨(1402,1423),[3]⟩,
  ⟨(1407,1416),[7]⟩,
  ⟨(1708,1726),[1]⟩,
  ⟨(1713,1729),[26]⟩,
  ⟨(1718,1721),[29]⟩,
  ⟨(1723,1725),[41]⟩,
  ⟨(1724,1727),[14]⟩,
  ⟨(1993,2005),[4]⟩,
  ⟨(1994,2006),[21]⟩,
  ⟨(1994,2017),[31]⟩,
  ⟨(1995,2009),[32]⟩,
  ⟨(1995,2021),[17]⟩,
  ⟨(1996,2003),[5]⟩,
  ⟨(1996,2010),[47]⟩,
  ⟨(1996,2013),[18]⟩,
  ⟨(1998,2006),[10]⟩,
  ⟨(1998,2007),[33]⟩,
  ⟨(1999,2011),[19]⟩,
  ⟨(1999,2017),[43]⟩,
  ⟨(2001,2002),[35]⟩,
  ⟨(2001,2008),[22]⟩,
  ⟨(2002,2006),[23]⟩,
  ⟨(2002,2009),[37]⟩,
  ⟨(2003,2005),[6]⟩,
  ⟨(2004,2008),[8, 36]⟩,
  ⟨(2005,2006),[9]⟩,
  ⟨(2262,2303),[25]⟩,
  ⟨(2282,2286),[30]⟩,
  ⟨(2282,2295),[40]⟩,
  ⟨(2283,2293),[12]⟩,
  ⟨(2284,2292),[15]⟩,
  ⟨(2584,2600),[38]⟩,
  ⟨(2588,2593),[24]⟩,
  ⟨(2590,2599),[44]⟩,
  ⟨(2592,2595),[50]⟩,
  ⟨(2593,2597),[45]⟩,
  ⟨(2593,2602),[48]⟩,
  ⟨(2594,2600),[49]⟩,
  ⟨(2595,2599),[34]⟩,
  ⟨(2596,2603),[20]⟩,
  ⟨(2599,2600),[46]⟩,
  ⟨(2831,2869),[39]⟩,
  ⟨(2836,2863),[51]⟩,
  ⟨(2845,2860),[16]⟩,
  ⟨(2850,2851),[13]⟩,
  ⟨(2850,2855),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1529
