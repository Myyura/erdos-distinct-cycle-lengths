module
public import DistinctCycleLengths.V2K14GroupEvidence2934
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2934
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1758,1762),2⟩,⟨(1764,1769),8⟩,⟨(1776,1779),1⟩,⟨(1782,1786),5⟩,⟨(1800,1803),3⟩,⟨(2340,2346),1⟩,⟨(2358,2363),8⟩,⟨(2364,2370),8⟩,⟨(2376,2380),3⟩,⟨(2382,2387),14⟩,⟨(2400,2404),4⟩,⟨(2910,2920),2⟩,⟨(2922,2930),6⟩,⟨(2940,2947),13⟩,⟨(2946,2954),7⟩,⟨(2958,2964),17⟩,⟨(2964,2971),25⟩,⟨(2976,2981),1⟩,⟨(2982,2988),33⟩,⟨(3000,3005),1⟩,⟨(3504,3514),2⟩,⟨(3522,3531),13⟩,⟨(3528,3538),8⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3540,3548),28⟩,⟨(3546,3555),31⟩,⟨(3558,3565),33⟩,⟨(3564,3572),47⟩,⟨(3576,3582),2⟩,⟨(3582,3589),37⟩,⟨(3600,3606),2⟩,⟨(4086,4098),6⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(4104,4115),17⟩,⟨(4110,4122),7⟩,⟨(4122,4132),36⟩,⟨(4128,4139),27⟩,⟨(4140,4149),62⟩,⟨(4146,4156),51⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4158,4166),52⟩,⟨(4164,4173),68⟩,⟨(4176,4183),6⟩,⟨(4182,4190),29⟩,⟨(4668,4682),1⟩,⟨(4686,4699),6⟩,⟨(4692,4706),6⟩,⟨(4704,4716),21⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4710,4723),18⟩,⟨(4722,4733),51⟩,⟨(4728,4740),34⟩,⟨(4740,4750),80⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4746,4757),49⟩,⟨(4758,4767),53⟩,⟨(4764,4774),61⟩,⟨(4776,4784),7⟩,⟨(4782,4791),21⟩,⟨(4800,4808),3⟩,⟨(5250,5266),2⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5268,5283),6⟩,⟨(5274,5290),3⟩,⟨(5286,5300),10⟩,⟨(5292,5307),8⟩,⟨(5304,5317),22⟩,⟨(5310,5324),19⟩,⟨(5322,5334),50⟩,⟨(5328,5341),18⟩,⟨(5340,5351),52⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(5346,5358),29⟩,⟨(5358,5368),27⟩,⟨(5364,5375),28⟩,⟨(5382,5392),6⟩,⟨(5874,5891),2⟩,⟨(5886,5901),1⟩,⟨(5904,5918),3⟩,⟨(5910,5925),1⟩,⟨(5922,5935),7⟩,⟨(5928,5942),3⟩,⟨(5940,5952),4⟩,⟨(5946,5959),3⟩,⟨(5958,5969),4⟩,⟨(5964,5976),1⟩,⟨(5976,5986),3⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7]
theorem source_report : report = MovingHistogram.lookup 2978 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2978 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2934
