module
public import DistinctCycleLengths.V2K14GroupEvidence2829
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2829
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1124,1128),2⟩,⟨(1404,1407),1⟩,⟨(1404,1408),1⟩,⟨(1406,1410),3⟩,⟨(1408,1411),2⟩,⟨(1688,1691),2⟩,⟨(1688,1692),1⟩,⟨(1966,1971),1⟩,⟨(1966,1972),1⟩,⟨(1968,1974),1⟩,⟨(1970,1974),3⟩,⟨(1970,1975),3⟩,⟨(2248,2253),1⟩,⟨(2248,2254),1⟩,⟨(2248,2255),3⟩,⟨(2250,2254),1⟩,⟨(2250,2255),4⟩,⟨(2250,2256),2⟩,⟨(2252,2256),1⟩,⟨(2252,2257),2⟩,⟨(2530,2535),2⟩,⟨(2530,2537),3⟩,⟨(2532,2536),1⟩,⟨(2532,2537),4⟩,⟨(2532,2538),5⟩,⟨(2532,2539),5⟩,⟨(2534,2540),1⟩,⟨(2810,2817),1⟩,⟨(2810,2818),1⟩,⟨(2810,2819),1⟩,⟨(2812,2817),3⟩,⟨(2812,2818),8⟩,⟨(2812,2819),13⟩,⟨(2812,2820),4⟩,⟨(2812,2821),2⟩,⟨(2814,2820),6⟩,⟨(2814,2821),8⟩,⟨(2814,2822),3⟩,⟨(2816,2821),1⟩,⟨(3092,3098),1⟩,⟨(3092,3099),7⟩,⟨(3092,3100),6⟩,⟨(3092,3101),1⟩,⟨(3092,3103),2⟩,⟨(3094,3100),5⟩,⟨(3094,3101),19⟩,⟨(3094,3102),18⟩,⟨(3094,3103),4⟩,⟨(3096,3101),2⟩,⟨(3096,3102),1⟩,⟨(3096,3103),2⟩,⟨(3096,3104),2⟩,⟨(3374,3380),1⟩,⟨(3374,3381),9⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3374,3382),20⟩,⟨(3374,3383),19⟩,⟨(3374,3384),2⟩,⟨(3376,3382),2⟩,⟨(3376,3383),3⟩,⟨(3376,3384),18⟩,⟨(3376,3385),10⟩,⟨(3376,3386),4⟩,⟨(3378,3384),1⟩,⟨(3378,3385),2⟩,⟨(3654,3662),7⟩,⟨(3654,3663),12⟩,⟨(3654,3664),7⟩,⟨(3656,3663),1⟩,⟨(3656,3664),22⟩,⟨(3656,3665),31⟩,⟨(3656,3666),25⟩,⟨(3656,3667),8⟩,⟨(3658,3665),2⟩,⟨(3658,3666),4⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3658,3667),7⟩,⟨(3658,3668),5⟩,⟨(3660,3667),2⟩,⟨(3936,3944),4⟩,⟨(3936,3945),15⟩,⟨(3936,3946),24⟩,⟨(3936,3947),10⟩,⟨(3936,3948),2⟩,⟨(3938,3945),2⟩,⟨(3938,3946),2⟩,⟨(3938,3947),24⟩,⟨(3938,3948),30⟩,⟨(3938,3949),8⟩,⟨(3938,3950),5⟩,⟨(3940,3947),2⟩,⟨(3940,3948),7⟩,⟨(3940,3949),3⟩,⟨(4216,4226),3⟩,⟨(4216,4227),7⟩,⟨(4216,4228),2⟩,⟨(4218,4227),9⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4218,4228),29⟩,⟨(4218,4229),23⟩,⟨(4218,4230),12⟩,⟨(4218,4231),2⟩,⟨(4220,4227),2⟩,⟨(4220,4228),9⟩,⟨(4220,4229),13⟩,⟨(4220,4230),10⟩,⟨(4220,4231),11⟩,⟨(4220,4232),5⟩,⟨(4222,4230),1⟩,⟨(4222,4231),5⟩,⟨(4498,4508),9⟩,⟨(4498,4509),17⟩,⟨(4498,4510),18⟩,⟨(4498,4511),8⟩,⟨(4498,4512),2⟩,⟨(4500,4509),4⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4500,4510),21⟩,⟨(4500,4511),32⟩,⟨(4500,4512),18⟩,⟨(4500,4513),10⟩,⟨(4500,4514),3⟩,⟨(4502,4511),8⟩,⟨(4502,4512),12⟩,⟨(4502,4513),6⟩,⟨(4778,4790),1⟩,⟨(4780,4790),2⟩,⟨(4780,4791),20⟩,⟨(4780,4792),22⟩,⟨(4780,4793),7⟩,⟨(4780,4794),6⟩,⟨(4780,4795),4⟩,⟨(4782,4791),4⟩,⟨(4782,4792),18⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4782,4793),16⟩,⟨(4782,4794),17⟩,⟨(4782,4795),10⟩,⟨(4782,4796),4⟩,⟨(4784,4794),4⟩,⟨(4784,4795),4⟩,⟨(5060,5072),2⟩,⟨(5060,5073),6⟩,⟨(5060,5074),4⟩,⟨(5062,5072),4⟩,⟨(5062,5073),7⟩,⟨(5062,5074),13⟩,⟨(5062,5075),15⟩,⟨(5062,5076),9⟩,⟨(5062,5077),3⟩,⟨(5062,5078),2⟩,⟨(5064,5074),9⟩,⟨(5064,5075),11⟩,⟨(5064,5076),11⟩,⟨(5064,5077),4⟩,⟨(5342,5354),4⟩,⟨(5342,5355),9⟩,⟨(5342,5356),7⟩,⟨(5342,5357),3⟩,⟨(5342,5358),3⟩,⟨(5344,5355),7⟩,⟨(5344,5356),5⟩,⟨(5344,5357),5⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5344,5358),6⟩,⟨(5344,5359),3⟩,⟨(5346,5358),3⟩,⟨(5346,5359),1⟩,⟨(5624,5637),3⟩,⟨(5624,5638),2⟩,⟨(5624,5639),3⟩,⟨(5626,5638),1⟩,⟨(5626,5639),4⟩,⟨(5626,5640),3⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2873 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2873 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2829
