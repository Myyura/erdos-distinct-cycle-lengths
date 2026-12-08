module
public import DistinctCycleLengths.V2K14GroupEvidence2949
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2949
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1160,1164),2⟩,⟨(1414,1419),3⟩,⟨(1438,1443),5⟩,⟨(1692,1698),1⟩,⟨(1716,1722),1⟩,⟨(1994,2001),2⟩,⟨(2018,2025),2⟩,⟨(2248,2256),3⟩,⟨(2272,2280),5⟩,⟨(2296,2304),9⟩,⟨(2320,2328),4⟩,⟨(2526,2535),1⟩,⟨(2550,2559),3⟩,⟨(2574,2583),12⟩,⟨(2598,2607),4⟩,⟨(2828,2838),9⟩,⟨(2852,2862),19⟩,⟨(2876,2886),14⟩,⟨(2900,2910),3⟩,⟨(3082,3093),4⟩,⟨(3106,3117),12⟩,⟨(3130,3141),24⟩,⟨(3154,3165),40⟩,⟨(3178,3189),14⟩,⟨(3384,3396),4⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3408,3420),24⟩,⟨(3432,3444),42⟩,⟨(3456,3468),20⟩,⟨(3638,3651),1⟩,⟨(3662,3675),9⟩,⟨(3686,3699),13⟩,⟨(3710,3723),32⟩,⟨(3734,3747),38⟩,⟨(3758,3771),11⟩,⟨(3916,3930),3⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3940,3954),9⟩,⟨(3964,3978),18⟩,⟨(3988,4002),33⟩,⟨(4012,4026),50⟩,⟨(4036,4050),31⟩,⟨(4060,4074),6⟩,⟨(4218,4233),3⟩,⟨(4242,4257),14⟩,⟨(4266,4281),24⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4290,4305),55⟩,⟨(4314,4329),34⟩,⟨(4338,4353),8⟩,⟨(4472,4488),1⟩,⟨(4496,4512),1⟩,⟨(4520,4536),9⟩,⟨(4544,4560),39⟩,⟨(4568,4584),37⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4592,4608),31⟩,⟨(4616,4632),34⟩,⟨(4640,4656),2⟩,⟨(4750,4767),3⟩,⟨(4798,4815),9⟩,⟨(4822,4839),31⟩,⟨(4846,4863),31⟩,⟨(4870,4887),32⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4894,4911),33⟩,⟨(4918,4935),11⟩,⟨(5076,5094),5⟩,⟨(5100,5118),12⟩,⟨(5124,5142),6⟩,⟨(5148,5166),17⟩,⟨(5172,5190),31⟩,⟨(5196,5214),8⟩,⟨(5220,5238),1⟩,⟨(5354,5373),2⟩,⟨(5378,5397),7⟩,⟨(5402,5421),7⟩,⟨(5426,5445),12⟩,⟨(5450,5469),13⟩,⟨(5474,5493),8⟩,⟨(5498,5517),3⟩,⟨(5560,5580),1⟩,⟨(5656,5676),3⟩,⟨(5680,5700),1⟩,⟨(5728,5748),3⟩,⟨(5752,5772),1⟩,⟨(5776,5796),2⟩,⟨(5800,5820),1⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 2993 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2993 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2949
