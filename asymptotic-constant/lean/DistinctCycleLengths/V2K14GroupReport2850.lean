module
public import DistinctCycleLengths.V2K14GroupEvidence2850
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2850
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1115,1129),1⟩,⟨(1120,1124),4⟩,⟨(1381,1400),1⟩,⟨(1460,1465),1⟩,⟨(1680,1686),4⟩,⟨(1689,1701),1⟩,⟨(1905,1926),2⟩,⟨(1943,1960),1⟩,⟨(1948,1955),1⟩,⟨(1974,1977),1⟩,⟨(1986,1989),1⟩,⟨(2020,2027),1⟩,⟨(2022,2025),1⟩,⟨(2201,2215),2⟩,⟨(2206,2210),2⟩,⟨(2240,2248),9⟩,⟨(2249,2263),1⟩,⟨(2254,2258),1⟩,⟨(2279,2305),2⟩,⟨(2284,2300),2⟩,⟨(2467,2486),6⟩,⟨(2472,2481),2⟩,⟨(2498,2503),2⟩,⟨(2505,2520),2⟩,⟨(2510,2515),1⟩,⟨(2536,2537),8⟩,⟨(2546,2551),2⟩,⟨(2553,2568),1⟩,⟨(2558,2563),1⟩,⟨(2580,2589),1⟩,⟨(2755,2783),2⟩,⟨(2761,2777),1⟩,⟨(2766,2772),1⟩,⟨(2793,2817),1⟩,⟨(2800,2810),7⟩,⟨(2809,2825),5⟩,⟨(2814,2820),1⟩,⟨(2841,2865),1⟩,⟨(2846,2860),1⟩,⟨(2848,2858),3⟩,⟨(3029,3046),6⟩,⟨(3034,3041),6⟩,⟨(3058,3065),2⟩,⟨(3060,3063),2⟩,⟨(3067,3080),2⟩,⟨(3072,3075),2⟩,⟨(3077,3094),1⟩,⟨(3097,3098),24⟩,⟨(3106,3113),3⟩,⟨(3108,3111),1⟩,⟨(3115,3128),8⟩,⟨(3120,3123),8⟩,⟨(3145,3146),1⟩,⟨(3317,3343),4⟩,⟨(3321,3339),8⟩,⟨(3322,3338),2⟩,⟨(3326,3334),8⟩,⟨(3355,3377),9⟩,⟨(3360,3372),11⟩,⟨(3365,3391),1⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3369,3387),6⟩,⟨(3370,3386),2⟩,⟨(3374,3382),5⟩,⟨(3403,3425),5⟩,⟨(3408,3420),20⟩,⟨(3591,3606),8⟩,⟨(3596,3601),6⟩,⟨(3618,3627),6⟩,⟨(3622,3623),6⟩,⟨(3629,3640),10⟩,⟨(3634,3635),2⟩,⟨(3639,3654),2⟩,⟨(3657,3660),12⟩,⟨(3666,3675),17⟩,⟨(3670,3671),3⟩,⟨(3677,3688),9⟩,⟨(3682,3683),9⟩,⟨(3700,3713),1⟩,⟨(3705,3708),1⟩,⟨(3879,3903),20⟩,⟨(3881,3901),22⟩,⟨(3884,3898),4⟩,⟨(3886,3896),22⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3917,3937),15⟩,⟨(3920,3934),5⟩,⟨(3922,3932),9⟩,⟨(3929,3949),7⟩,⟨(3932,3946),6⟩,⟨(3934,3944),6⟩,⟨(3963,3987),18⟩,⟨(3965,3985),6⟩,⟨(3968,3982),20⟩,⟨(3970,3980),6⟩,⟨(4153,4166),7⟩,⟨(4158,4161),8⟩,⟨(4178,4189),13⟩,⟨(4183,4184),13⟩,⟨(4191,4200),10⟩,⟨(4195,4196),10⟩,⟨(4201,4214),10⟩,⟨(4206,4209),2⟩,⟨(4217,4222),7⟩,⟨(4226,4237),17⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4231,4232),17⟩,⟨(4239,4248),13⟩,⟨(4243,4244),13⟩,⟨(4260,4275),1⟩,⟨(4265,4270),5⟩,⟨(4441,4463),31⟩,⟨(4446,4458),28⟩,⟨(4479,4497),11⟩,⟨(4484,4492),15⟩,⟨(4489,4511),9⟩,⟨(4494,4506),18⟩,⟨(4523,4549),20⟩,⟨(4527,4545),10⟩,⟨(4528,4544),8⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4532,4540),10⟩,⟨(4715,4726),1⟩,⟨(4720,4721),7⟩,⟨(4738,4751),19⟩,⟨(4743,4746),19⟩,⟨(4755,4758),10⟩,⟨(4763,4774),26⟩,⟨(4768,4769),12⟩,⟨(4786,4799),3⟩,⟨(4791,4794),17⟩,⟨(4801,4808),6⟩,⟨(4803,4806),6⟩,⟨(4820,4837),5⟩,⟨(4825,4832),5⟩,⟨(5001,5025),1⟩,⟨(5003,5023),5⟩,⟨(5006,5020),1⟩,⟨(5008,5018),23⟩,⟨(5041,5057),4⟩,⟨(5046,5052),11⟩,⟨(5049,5073),2⟩,⟨(5051,5071),6⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5054,5068),8⟩,⟨(5056,5066),12⟩,⟨(5083,5111),8⟩,⟨(5088,5106),3⟩,⟨(5089,5105),5⟩,⟨(5094,5100),5⟩,⟨(5281,5282),1⟩,⟨(5298,5313),7⟩,⟨(5303,5308),7⟩,⟨(5325,5334),15⟩,⟨(5329,5330),4⟩,⟨(5351,5356),3⟩,⟨(5363,5368),2⟩,⟨(5380,5399),5⟩,⟨(5570,5578),5⟩,⟨(5608,5612),4⟩,⟨(5613,5631),1⟩,⟨(5614,5630),2⟩,⟨(5618,5626),2⟩,⟨(5643,5673),3⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 2894 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2894 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2850
