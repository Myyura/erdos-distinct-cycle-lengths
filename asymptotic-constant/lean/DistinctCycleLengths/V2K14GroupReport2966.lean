module
public import DistinctCycleLengths.V2K14GroupEvidence2966
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2966
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1120,1124),2⟩,⟨(1122,1144),1⟩,⟨(1395,1410),1⟩,⟨(1395,1416),2⟩,⟨(1400,1405),2⟩,⟨(1403,1424),1⟩,⟨(1670,1696),2⟩,⟨(1676,1690),1⟩,⟨(1955,2000),1⟩,⟨(1957,1976),1⟩,⟨(1960,1967),3⟩,⟨(1965,1984),1⟩,⟨(2228,2266),2⟩,⟨(2230,2258),3⟩,⟨(2236,2274),1⟩,⟨(2238,2250),3⟩,⟨(2238,2256),2⟩,⟨(2240,2248),2⟩,⟨(2254,2256),1⟩,⟨(2507,2570),1⟩,⟨(2509,2546),3⟩,⟨(2510,2539),5⟩,⟨(2517,2554),2⟩,⟨(2519,2530),6⟩,⟨(2520,2529),2⟩,⟨(2526,2529),3⟩,⟨(2527,2550),1⟩,⟨(2534,2537),3⟩,⟨(2788,2850),1⟩,⟨(2790,2820),7⟩,⟨(2790,2826),5⟩,⟨(2798,2834),2⟩,⟨(2798,2840),1⟩,⟨(2800,2810),13⟩,⟨(2800,2816),5⟩,⟨(2806,2810),3⟩,⟨(2808,2824),3⟩,⟨(2814,2818),4⟩,⟨(3069,3130),1⟩,⟨(3070,3101),12⟩,⟨(3071,3106),5⟩,⟨(3079,3114),3⟩,⟨(3079,3120),3⟩,⟨(3080,3091),22⟩,⟨(3081,3090),5⟩,⟨(3081,3096),9⟩,⟨(3086,3091),4⟩,⟨(3089,3104),10⟩,⟨(3089,3110),3⟩,⟨(3094,3099),7⟩,⟨(3350,3382),2⟩,⟨(3350,3410),4⟩,⟨(3352,3386),5⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3360,3372),23⟩,⟨(3360,3394),4⟩,⟨(3360,3400),5⟩,⟨(3362,3370),5⟩,⟨(3362,3376),16⟩,⟨(3366,3372),7⟩,⟨(3370,3384),16⟩,⟨(3370,3390),5⟩,⟨(3374,3380),6⟩,⟨(3630,3663),9⟩,⟨(3631,3690),3⟩,⟨(3633,3666),6⟩,⟨(3640,3653),18⟩,⟨(3641,3674),5⟩,⟨(3641,3680),9⟩,⟨(3643,3650),6⟩,⟨(3643,3656),16⟩,⟨(3646,3653),5⟩,⟨(3651,3664),16⟩,⟨(3651,3670),3⟩,⟨(3654,3661),7⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3910,3944),15⟩,⟨(3912,3970),1⟩,⟨(3914,3946),3⟩,⟨(3920,3934),26⟩,⟨(3922,3954),6⟩,⟨(3922,3960),16⟩,⟨(3924,3930),8⟩,⟨(3924,3936),16⟩,⟨(3926,3934),10⟩,⟨(3932,3944),21⟩,⟨(3932,3950),10⟩,⟨(3934,3942),5⟩,⟨(4190,4225),5⟩,⟨(4193,4250),7⟩,⟨(4195,4226),8⟩,⟨(4200,4215),14⟩,⟨(4203,4234),10⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4203,4240),22⟩,⟨(4205,4210),11⟩,⟨(4205,4216),30⟩,⟨(4206,4215),9⟩,⟨(4213,4224),25⟩,⟨(4213,4230),6⟩,⟨(4214,4223),4⟩,⟨(4470,4506),12⟩,⟨(4474,4530),7⟩,⟨(4476,4506),7⟩,⟨(4480,4496),13⟩,⟨(4484,4514),9⟩,⟨(4484,4520),25⟩,⟨(4486,4490),13⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4486,4496),27⟩,⟨(4494,4504),28⟩,⟨(4494,4510),3⟩,⟨(4750,4787),8⟩,⟨(4755,4810),7⟩,⟨(4757,4786),5⟩,⟨(4760,4777),14⟩,⟨(4765,4794),8⟩,⟨(4765,4800),25⟩,⟨(4766,4777),16⟩,⟨(4767,4770),8⟩,⟨(4767,4776),19⟩,⟨(4774,4785),9⟩,⟨(4775,4784),14⟩,⟨(4775,4790),9⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5030,5068),2⟩,⟨(5036,5090),6⟩,⟨(5038,5066),6⟩,⟨(5040,5058),7⟩,⟨(5046,5058),6⟩,⟨(5046,5074),7⟩,⟨(5046,5080),18⟩,⟨(5048,5050),3⟩,⟨(5048,5056),13⟩,⟨(5054,5066),11⟩,⟨(5056,5064),10⟩,⟨(5056,5070),1⟩,⟨(5317,5370),1⟩,⟨(5319,5346),1⟩,⟨(5320,5339),5⟩,⟨(5326,5339),3⟩,⟨(5327,5354),1⟩,⟨(5327,5360),9⟩,⟨(5329,5330),1⟩,⟨(5329,5336),5⟩,⟨(5334,5347),5⟩,⟨(5337,5344),7⟩,⟨(5337,5350),4⟩,⟨(5590,5630),1⟩,⟨(5598,5650),1⟩,⟨(5600,5620),1⟩,⟨(5600,5626),2⟩,⟨(5608,5634),1⟩,⟨(5608,5640),3⟩,⟨(5610,5616),2⟩,⟨(5614,5628),1⟩,⟨(5618,5630),2⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 3010 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3010 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2966
