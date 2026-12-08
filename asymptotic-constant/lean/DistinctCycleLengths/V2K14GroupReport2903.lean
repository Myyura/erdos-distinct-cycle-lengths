module
public import DistinctCycleLengths.V2K14GroupEvidence2903
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2903
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1120,1122),3⟩,⟨(1138,1144),2⟩,⟨(1415,1424),2⟩,⟨(1656,1660),2⟩,⟨(1674,1682),1⟩,⟨(1692,1704),4⟩,⟨(1924,1929),8⟩,⟨(1969,1984),4⟩,⟨(2192,2198),1⟩,⟨(2210,2220),1⟩,⟨(2228,2242),3⟩,⟨(2240,2244),1⟩,⟨(2258,2266),1⟩,⟨(2276,2288),1⟩,⟨(2478,2489),2⟩,⟨(2505,2522),4⟩,⟨(2508,2513),8⟩,⟨(2523,2544),2⟩,⟨(2535,2546),4⟩,⟨(2553,2568),6⟩,⟨(2725,2745),2⟩,⟨(2746,2758),1⟩,⟨(2755,2769),10⟩,⟨(2764,2780),3⟩,⟨(2776,2782),2⟩,⟨(2782,2802),3⟩,⟨(2794,2804),1⟩,⟨(2812,2826),5⟩,⟨(2830,2848),3⟩,⟨(3032,3049),6⟩,⟨(3041,3060),4⟩,⟨(3062,3073),12⟩,⟨(3071,3084),6⟩,⟨(3089,3106),16⟩,⟨(3264,3274),1⟩,⟨(3282,3296),1⟩,⟨(3300,3318),3⟩,⟨(3309,3329),38⟩,⟨(3312,3320),3⟩,⟨(3318,3340),3⟩,⟨(3330,3342),1⟩,⟨(3336,3362),1⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3339,3353),22⟩,⟨(3348,3364),5⟩,⟨(3354,3384),1⟩,⟨(3366,3386),6⟩,⟨(3396,3410),2⟩,⟨(3414,3432),1⟩,⟨(3577,3598),4⟩,⟨(3586,3609),6⟩,⟨(3607,3622),8⟩,⟨(3616,3633),40⟩,⟨(3625,3644),20⟩,⟨(3643,3666),4⟩,⟨(3646,3657),2⟩,⟨(3836,3856),3⟩,⟨(3854,3878),3⟩,⟨(3863,3889),10⟩,⟨(3866,3880),1⟩,⟨(3872,3900),1⟩,⟨(3884,3902),5⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3893,3913),110⟩,⟨(3902,3924),7⟩,⟨(3920,3946),1⟩,⟨(3923,3937),14⟩,⟨(3932,3948),2⟩,⟨(3950,3970),3⟩,⟨(4095,4114),2⟩,⟨(4113,4136),4⟩,⟨(4140,4169),2⟩,⟨(4143,4160),10⟩,⟨(4161,4182),24⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4170,4193),66⟩,⟨(4179,4204),6⟩,⟨(4200,4217),30⟩,⟨(4209,4228),6⟩,⟨(4390,4416),3⟩,⟨(4408,4438),1⟩,⟨(4420,4440),5⟩,⟨(4426,4460),1⟩,⟨(4438,4462),8⟩,⟨(4447,4473),22⟩,⟨(4456,4484),3⟩,⟨(4468,4486),2⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4477,4497),82⟩,⟨(4486,4508),3⟩,⟨(4507,4521),2⟩,⟨(4649,4674),4⟩,⟨(4694,4729),8⟩,⟨(4697,4720),28⟩,⟨(4715,4742),8⟩,⟨(4724,4753),12⟩,⟨(4745,4766),12⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4754,4777),74⟩,⟨(4784,4801),4⟩,⟨(4926,4954),4⟩,⟨(4944,4976),1⟩,⟨(4962,4998),2⟩,⟨(4974,5000),9⟩,⟨(4992,5022),5⟩,⟨(5004,5024),2⟩,⟨(5022,5046),3⟩,⟨(5031,5057),14⟩,⟨(5061,5081),8⟩,⟨(5203,5234),2⟩,⟨(5233,5258),6⟩,⟨(5251,5280),10⟩,⟨(5278,5313),8⟩,⟨(5281,5304),18⟩,⟨(5308,5337),2⟩,⟨(5338,5361),14⟩,⟨(5480,5514),2⟩,⟨(5498,5536),3⟩,⟨(5510,5538),1⟩,⟨(5528,5560),7⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5558,5584),3⟩,⟨(5615,5641),2⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2947 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2947 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2903
