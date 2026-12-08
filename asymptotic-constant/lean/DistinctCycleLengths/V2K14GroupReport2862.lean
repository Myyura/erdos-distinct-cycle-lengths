module
public import DistinctCycleLengths.V2K14GroupEvidence2862
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2862
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1100,1120),2⟩,⟨(1120,1124),2⟩,⟨(1400,1405),3⟩,⟨(1448,1453),2⟩,⟨(1680,1686),4⟩,⟨(1943,1960),2⟩,⟨(1960,1967),4⟩,⟨(2008,2015),2⟩,⟨(2224,2240),2⟩,⟨(2240,2248),4⟩,⟨(2288,2296),6⟩,⟨(2505,2520),4⟩,⟨(2520,2529),16⟩,⟨(2568,2577),2⟩,⟨(2786,2800),2⟩,⟨(2800,2810),18⟩,⟨(2848,2858),12⟩,⟨(3067,3080),18⟩,⟨(3080,3091),42⟩,⟨(3115,3128),1⟩,⟨(3128,3139),14⟩,⟨(3348,3360),20⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3360,3372),46⟩,⟨(3396,3408),9⟩,⟨(3408,3420),28⟩,⟨(3629,3640),28⟩,⟨(3640,3653),42⟩,⟨(3677,3688),19⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3688,3701),43⟩,⟨(3910,3920),50⟩,⟨(3920,3934),71⟩,⟨(3958,3968),28⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3968,3982),43⟩,⟨(4191,4200),44⟩,⟨(4200,4215),61⟩,⟨(4239,4248),48⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4248,4263),68⟩,⟨(4472,4480),68⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4480,4496),72⟩,⟨(4520,4528),40⟩,⟨(4528,4544),56⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4753,4760),66⟩,⟨(4760,4777),69⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4801,4808),68⟩,⟨(4808,4825),72⟩,⟨(5034,5040),60⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(5040,5058),46⟩,⟨(5082,5088),58⟩,⟨(5088,5106),65⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(5315,5320),46⟩,⟨(5320,5339),40⟩,⟨(5363,5368),62⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(5368,5387),54⟩,⟨(5596,5600),24⟩,⟨(5600,5620),19⟩,⟨(5644,5648),44⟩,⟨(5648,5668),30⟩,⟨(5877,5880),16⟩,⟨(5880,5901),7⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(5925,5928),26⟩,⟨(5928,5949),9⟩,⟨(6158,6160),4⟩,⟨(6160,6182),4⟩,⟨(6206,6208),4⟩,⟨(6208,6230),6⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11]
theorem source_report : report = MovingHistogram.lookup 2906 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2906 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2862
