module
public import DistinctCycleLengths.V2K14GroupEvidence2904
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2904
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1104,1106),2⟩,⟨(1112,1114),2⟩,⟨(1120,1122),2⟩,⟨(1640,1645),2⟩,⟨(1642,1646),1⟩,⟨(1648,1653),1⟩,⟨(1650,1654),1⟩,⟨(1658,1662),2⟩,⟨(1664,1669),1⟩,⟨(1666,1670),1⟩,⟨(1674,1678),1⟩,⟨(2196,2202),1⟩,⟨(2198,2203),2⟩,⟨(2204,2210),4⟩,⟨(2206,2211),7⟩,⟨(2212,2218),1⟩,⟨(2214,2219),7⟩,⟨(2216,2220),1⟩,⟨(2222,2227),5⟩,⟨(2224,2228),2⟩,⟨(2230,2235),3⟩,⟨(2232,2236),1⟩,⟨(2730,2740),2⟩,⟨(2742,2750),2⟩,⟨(2744,2751),3⟩,⟨(2750,2758),2⟩,⟨(2752,2759),8⟩,⟨(2758,2766),2⟩,⟨(2760,2767),10⟩,⟨(2762,2768),2⟩,⟨(2768,2775),8⟩,⟨(2770,2776),4⟩,⟨(2772,2777),1⟩,⟨(2776,2783),3⟩,⟨(2778,2784),2⟩,⟨(2780,2785),2⟩,⟨(2788,2793),1⟩,⟨(3272,3282),2⟩,⟨(3280,3290),8⟩,⟨(3288,3298),14⟩,⟨(3290,3299),3⟩,⟨(3296,3306),16⟩,⟨(3298,3307),13⟩,⟨(3300,3308),1⟩,⟨(3304,3314),14⟩,⟨(3306,3315),9⟩,⟨(3308,3316),2⟩,⟨(3310,3317),1⟩,⟨(3312,3322),8⟩,⟨(3314,3323),4⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3316,3324),6⟩,⟨(3318,3325),8⟩,⟨(3320,3330),2⟩,⟨(3322,3331),6⟩,⟨(3324,3332),2⟩,⟨(3326,3333),14⟩,⟨(3330,3339),1⟩,⟨(3332,3340),1⟩,⟨(3334,3341),8⟩,⟨(3342,3349),1⟩,⟨(3826,3838),1⟩,⟨(3828,3839),2⟩,⟨(3834,3846),2⟩,⟨(3836,3847),3⟩,⟨(3838,3848),2⟩,⟨(3844,3855),8⟩,⟨(3846,3856),17⟩,⟨(3850,3862),2⟩,⟨(3852,3863),12⟩,⟨(3854,3864),38⟩,⟨(3856,3865),3⟩,⟨(3858,3870),1⟩,⟨(3860,3871),10⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3862,3872),66⟩,⟨(3864,3873),18⟩,⟨(3868,3879),5⟩,⟨(3870,3880),38⟩,⟨(3872,3881),19⟩,⟨(3878,3888),17⟩,⟨(3880,3889),9⟩,⟨(3886,3896),2⟩,⟨(3888,3897),6⟩,⟨(3896,3905),1⟩,⟨(4380,4394),1⟩,⟨(4382,4395),6⟩,⟨(4388,4402),4⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4390,4403),14⟩,⟨(4394,4405),1⟩,⟨(4396,4410),1⟩,⟨(4398,4411),11⟩,⟨(4400,4412),1⟩,⟨(4402,4413),5⟩,⟨(4406,4419),4⟩,⟨(4408,4420),4⟩,⟨(4410,4421),21⟩,⟨(4412,4422),10⟩,⟨(4414,4427),5⟩,⟨(4416,4428),1⟩,⟨(4418,4429),28⟩,⟨(4420,4430),24⟩,⟨(4422,4435),4⟩,⟨(4426,4437),17⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4428,4438),52⟩,⟨(4430,4439),1⟩,⟨(4434,4445),7⟩,⟨(4436,4446),24⟩,⟨(4438,4447),2⟩,⟨(4442,4453),1⟩,⟨(4444,4454),10⟩,⟨(4446,4455),1⟩,⟨(4918,4934),1⟩,⟨(4926,4942),1⟩,⟨(4934,4950),2⟩,⟨(4938,4952),1⟩,⟨(4940,4953),1⟩,⟨(4942,4958),1⟩,⟨(4946,4960),1⟩,⟨(4948,4961),13⟩,⟨(4950,4966),1⟩,⟨(4956,4969),27⟩,⟨(4962,4976),1⟩,⟨(4964,4977),28⟩,⟨(4970,4984),1⟩,⟨(4972,4985),20⟩,⟨(4976,4987),2⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4978,4988),2⟩,⟨(4980,4993),10⟩,⟨(4984,4995),4⟩,⟨(4986,4996),6⟩,⟨(4988,5001),4⟩,⟨(4992,5003),2⟩,⟨(4994,5004),18⟩,⟨(4996,5009),1⟩,⟨(5002,5012),6⟩,⟨(5010,5020),2⟩,⟨(5472,5490),2⟩,⟨(5480,5498),2⟩,⟨(5488,5506),2⟩,⟨(5500,5516),2⟩,⟨(5514,5527),1⟩,⟨(5522,5535),3⟩,⟨(5530,5543),4⟩,⟨(5538,5551),3⟩,⟨(5546,5559),1⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 2948 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2948 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2904
