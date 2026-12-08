module
public import DistinctCycleLengths.V2K14GroupEvidence2833
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2833
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1740,1745),3⟩,⟨(1746,1752),1⟩,⟨(1758,1762),1⟩,⟨(1764,1769),4⟩,⟨(1776,1779),1⟩,⟨(1782,1786),5⟩,⟨(1800,1803),4⟩,⟨(2340,2346),3⟩,⟨(2358,2363),3⟩,⟨(2364,2370),6⟩,⟨(2382,2387),19⟩,⟨(2400,2404),7⟩,⟨(2904,2913),1⟩,⟨(2910,2920),1⟩,⟨(2922,2930),8⟩,⟨(2940,2947),16⟩,⟨(2946,2954),7⟩,⟨(2958,2964),13⟩,⟨(2964,2971),22⟩,⟨(2982,2988),33⟩,⟨(3000,3005),4⟩,⟨(3504,3514),8⟩,⟨(3522,3531),23⟩,⟨(3528,3538),1⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3540,3548),30⟩,⟨(3546,3555),20⟩,⟨(3558,3565),14⟩,⟨(3564,3572),50⟩,⟨(3576,3582),2⟩,⟨(3582,3589),47⟩,⟨(3600,3606),8⟩,⟨(4086,4098),7⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(4104,4115),27⟩,⟨(4110,4122),3⟩,⟨(4122,4132),42⟩,⟨(4128,4139),21⟩,⟨(4140,4149),62⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4146,4156),58⟩,⟨(4158,4166),25⟩,⟨(4164,4173),64⟩,⟨(4176,4183),2⟩,⟨(4182,4190),37⟩,⟨(4200,4207),13⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4668,4682),5⟩,⟨(4686,4699),14⟩,⟨(4704,4716),32⟩,⟨(4710,4723),12⟩,⟨(4722,4733),57⟩,⟨(4728,4740),18⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4740,4750),70⟩,⟨(4746,4757),51⟩,⟨(4758,4767),31⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4764,4774),64⟩,⟨(4776,4784),2⟩,⟨(4782,4791),43⟩,⟨(4800,4808),12⟩,⟨(5250,5266),4⟩,⟨(5268,5283),8⟩,⟨(5286,5300),19⟩,⟨(5292,5307),4⟩,⟨(5304,5317),25⟩,⟨(5310,5324),11⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(5322,5334),55⟩,⟨(5328,5341),24⟩,⟨(5340,5351),40⟩,⟨(5346,5358),28⟩,⟨(5358,5368),14⟩,⟨(5364,5375),26⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(5382,5392),21⟩,⟨(5400,5409),1⟩,⟨(5868,5884),2⟩,⟨(5904,5918),4⟩,⟨(5910,5925),1⟩,⟨(5922,5935),7⟩,⟨(5928,5942),2⟩,⟨(5940,5952),5⟩,⟨(5946,5959),3⟩,⟨(5958,5969),2⟩,⟨(5964,5976),1⟩,⟨(5976,5986),2⟩,⟨(5982,5993),3⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8]
theorem source_report : report = MovingHistogram.lookup 2877 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2877 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2833
