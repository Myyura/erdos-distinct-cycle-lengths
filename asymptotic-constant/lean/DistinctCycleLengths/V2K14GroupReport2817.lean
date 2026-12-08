module
public import DistinctCycleLengths.V2K14GroupEvidence2817
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2817
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1122,1188),1⟩,⟨(1130,1179),2⟩,⟨(1683,1782),1⟩,⟨(1690,1784),5⟩,⟨(1696,1758),2⟩,⟨(1709,1734),1⟩,⟨(1724,1740),5⟩,⟨(2250,2389),1⟩,⟨(2260,2358),1⟩,⟨(2270,2328),1⟩,⟨(2274,2376),1⟩,⟨(2283,2304),2⟩,⟨(2284,2345),4⟩,⟨(2288,2342),2⟩,⟨(2294,2314),11⟩,⟨(2301,2318),3⟩,⟨(2308,2332),4⟩,⟨(2831,2922),1⟩,⟨(2834,2981),1⟩,⟨(2840,2901),1⟩,⟨(2844,2898),2⟩,⟨(2844,2950),13⟩,⟨(2854,2919),6⟩,⟨(2857,2874),2⟩,⟨(2862,2912),12⟩,⟨(2864,2888),9⟩,⟨(2875,2888),17⟩,⟨(2878,2906),25⟩,⟨(2893,2902),1⟩,⟨(3366,3564),1⟩,⟨(3370,3599),1⟩,⟨(3390,3537),2⟩,⟨(3392,3516),2⟩,⟨(3394,3586),1⟩,⟨(3400,3506),2⟩,⟨(3404,3555),7⟩,⟨(3405,3492),2⟩,⟨(3410,3475),3⟩,⟨(3414,3524),14⟩,⟨(3418,3468),1⟩,⟨(3423,3506),7⟩,⟨(3424,3493),19⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3428,3542),4⟩,⟨(3431,3444),3⟩,⟨(3434,3462),11⟩,⟨(3436,3482),17⟩,⟨(3438,3511),15⟩,⟨(3448,3480),52⟩,⟨(3449,3458),24⟩,⟨(3454,3496),2⟩,⟨(3462,3498),4⟩,⟨(3467,3472),19⟩,⟨(3930,4204),1⟩,⟨(3953,4110),3⟩,⟨(3960,4111),1⟩,⟨(3964,4160),8⟩,⟨(3974,4129),17⟩,⟨(3979,4062),1⟩,⟨(3980,4049),2⟩,⟨(3984,4098),14⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3984,4100),5⟩,⟨(3988,4147),5⟩,⟨(3994,4067),27⟩,⟨(3997,4076),16⟩,⟨(3998,4116),37⟩,⟨(4004,4036),11⟩,⟨(4005,4014),1⟩,⟨(4008,4085),40⟩,⟨(4010,4052),18⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4018,4054),63⟩,⟨(4022,4103),3⟩,⟨(4023,4028),28⟩,⟨(4028,4066),20⟩,⟨(4032,4072),36⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4041,4042),59⟩,⟨(4490,4809),1⟩,⟨(4514,4796),1⟩,⟨(4524,4765),8⟩,⟨(4527,4680),2⟩,⟨(4530,4685),2⟩,⟨(4534,4734),5⟩,⟨(4540,4656),1⟩,⟨(4544,4703),17⟩,⟨(4545,4694),2⟩,⟨(4548,4752),8⟩,⟨(4550,4623),2⟩,⟨(4553,4632),2⟩,⟨(4554,4672),8⟩,⟨(4558,4670),15⟩,⟨(4558,4721),17⟩,⟨(4564,4641),23⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4568,4690),35⟩,⟨(4571,4646),31⟩,⟨(4574,4610),8⟩,⟨(4576,4684),1⟩,⟨(4578,4659),49⟩,⟨(4582,4708),2⟩,⟨(4584,4622),26⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4588,4628),56⟩,⟨(4589,4660),9⟩,⟨(4592,4677),28⟩,⟨(4597,4598),24⟩,⟨(4602,4636),50⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4602,4646),71⟩,⟨(4612,4615),74⟩,⟨(4620,4650),2⟩,⟨(4626,4633),19⟩,⟨(5074,5401),5⟩,⟨(5080,5321),1⟩,⟨(5084,5370),3⟩,⟨(5094,5339),8⟩,⟨(5100,5259),1⟩,⟨(5104,5308),6⟩,⟨(5106,5288),2⟩,⟨(5108,5357),1⟩,⟨(5114,5226),3⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(5114,5277),14⟩,⟨(5118,5326),12⟩,⟨(5119,5264),12⟩,⟨(5120,5197),1⟩,⟨(5124,5246),9⟩,⟨(5128,5295),27⟩,⟨(5132,5240),7⟩,⟨(5134,5215),14⟩,⟨(5138,5264),38⟩,⟨(5140,5178),1⟩,⟨(5144,5184),6⟩,⟨(5145,5216),34⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(5148,5233),48⟩,⟨(5150,5254),9⟩,⟨(5152,5282),29⟩,⟨(5158,5192),13⟩,⟨(5158,5202),41⟩,⟨(5162,5251),51⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(5163,5230),28⟩,⟨(5168,5171),10⟩,⟨(5172,5220),58⟩,⟨(5176,5206),41⟩,⟨(5181,5244),2⟩,⟨(5182,5189),44⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(5186,5238),27⟩,⟨(5194,5220),9⟩,⟨(5196,5207),62⟩,⟨(5634,6006),2⟩,⟨(5644,5975),4⟩,⟨(5664,5913),1⟩,⟨(5674,5882),2⟩,⟨(5675,5820),1⟩,⟨(5678,5931),7⟩,⟨(5680,5858),1⟩,⟨(5684,5851),7⟩,⟨(5688,5900),7⟩,⟨(5693,5834),3⟩,⟨(5694,5820),6⟩,⟨(5698,5869),14⟩,⟨(5701,5772),1⟩,⟨(5704,5789),3⟩,⟨(5706,5810),6⟩,⟨(5708,5838),12⟩,⟨(5711,5848),6⟩,⟨(5712,5887),8⟩,⟨(5714,5758),5⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(5718,5807),16⟩,⟨(5719,5786),5⟩,⟨(5722,5856),15⟩,⟨(5724,5727),2⟩,⟨(5724,5824),6⟩,⟨(5728,5776),19⟩,⟨(5732,5762),8⟩,⟨(5732,5825),14⟩,⟨(5737,5800),17⟩,⟨(5738,5745),2⟩,⟨(5742,5794),28⟩,⟨(5746,5843),11⟩,⟨(5750,5776),28⟩,⟨(5752,5763),13⟩,⟨(5755,5814),2⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(5756,5812),24⟩,⟨(5766,5781),15⟩,⟨(5768,5790),19⟩,⟨(5770,5830),3⟩,⟨(5780,5799),8⟩,⟨(6160,6655),1⟩,⟨(6234,6487),1⟩,⟨(6238,6536),1⟩,⟨(6240,6407),1⟩,⟨(6241,6452),1⟩,⟨(6270,6314),1⟩,⟨(6272,6492),2⟩,⟨(6278,6412),1⟩,⟨(6280,6380),1⟩,⟨(6282,6461),2⟩,⟨(6288,6381),1⟩,⟨(6292,6430),4⟩,⟨(6293,6356),1⟩,⟨(6298,6350),1⟩,⟨(6298,6394),4⟩,⟨(6306,6448),2⟩,⟨(6311,6370),4⟩,⟨(6312,6368),2⟩,⟨(6316,6417),1⟩,⟨(6324,6346),2⟩,⟨(6336,6355),3⟩,⟨(6340,6404),1⟩,⟨(6342,6360),1⟩,⟨(6350,6373),2⟩,⟨(6360,6374),1⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13]
theorem source_report : report = MovingHistogram.lookup 2861 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2861 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2817
