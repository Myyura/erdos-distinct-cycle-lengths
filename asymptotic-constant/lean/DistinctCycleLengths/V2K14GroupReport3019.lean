module
public import DistinctCycleLengths.V2K14GroupEvidence3019
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3019
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1106,1108),3⟩,⟨(1154,1156),2⟩,⟨(1156,1158),1⟩,⟨(1642,1646),4⟩,⟨(1690,1694),1⟩,⟨(1692,1696),1⟩,⟨(1910,1915),6⟩,⟨(1912,1917),4⟩,⟨(1958,1963),6⟩,⟨(2178,2184),3⟩,⟨(2212,2216),4⟩,⟨(2226,2232),1⟩,⟨(2228,2234),2⟩,⟨(2446,2453),4⟩,⟨(2448,2455),2⟩,⟨(2480,2485),2⟩,⟨(2482,2487),4⟩,⟨(2494,2501),2⟩,⟨(2528,2533),10⟩,⟨(2682,2692),1⟩,⟨(2714,2722),2⟩,⟨(2728,2738),1⟩,⟨(2748,2754),4⟩,⟨(2762,2770),2⟩,⟨(2764,2772),2⟩,⟨(2796,2802),2⟩,⟨(2798,2804),2⟩,⟨(2982,2991),2⟩,⟨(2984,2993),1⟩,⟨(3016,3023),12⟩,⟨(3018,3025),12⟩,⟨(3030,3039),1⟩,⟨(3032,3041),3⟩,⟨(3064,3071),24⟩,⟨(3078,3087),1⟩,⟨(3250,3260),4⟩,⟨(3252,3262),22⟩,⟨(3284,3292),5⟩,⟨(3298,3308),23⟩,⟨(3300,3310),11⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3332,3340),3⟩,⟨(3334,3342),3⟩,⟨(3346,3356),7⟩,⟨(3348,3358),1⟩,⟨(3382,3390),1⟩,⟨(3518,3529),2⟩,⟨(3520,3531),1⟩,⟨(3552,3561),12⟩,⟨(3554,3563),10⟩,⟨(3566,3577),1⟩,⟨(3568,3579),3⟩,⟨(3588,3595),2⟩,⟨(3600,3609),18⟩,⟨(3602,3611),12⟩,⟨(3614,3625),1⟩,⟨(3634,3641),6⟩,⟨(3648,3657),6⟩,⟨(3650,3659),6⟩,⟨(3786,3798),2⟩,⟨(3820,3830),3⟩,⟨(3822,3832),44⟩,⟨(3836,3848),2⟩,⟨(3868,3878),45⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3870,3880),41⟩,⟨(3884,3896),2⟩,⟨(3916,3926),38⟩,⟨(3918,3928),1⟩,⟨(4056,4069),2⟩,⟨(4088,4099),12⟩,⟨(4090,4101),10⟩,⟨(4102,4115),2⟩,⟨(4104,4117),4⟩,⟨(4122,4131),2⟩,⟨(4124,4133),5⟩,⟨(4136,4147),18⟩,⟨(4138,4149),22⟩,⟨(4170,4179),13⟩,⟨(4172,4181),1⟩,⟨(4184,4195),10⟩,⟨(4186,4197),8⟩,⟨(4218,4227),1⟩,⟨(4220,4229),2⟩,⟨(4322,4336),2⟩,⟨(4356,4368),1⟩,⟨(4372,4386),3⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4392,4402),26⟩,⟨(4404,4416),1⟩,⟨(4406,4418),3⟩,⟨(4420,4434),1⟩,⟨(4438,4448),26⟩,⟨(4440,4450),40⟩,⟨(4454,4466),1⟩,⟨(4486,4496),40⟩,⟨(4592,4607),4⟩,⟨(4624,4637),6⟩,⟨(4626,4639),16⟩,⟨(4638,4653),4⟩,⟨(4640,4655),6⟩,⟨(4658,4669),2⟩,⟨(4660,4671),5⟩,⟨(4672,4685),18⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4674,4687),32⟩,⟨(4688,4703),2⟩,⟨(4706,4717),13⟩,⟨(4708,4719),7⟩,⟨(4720,4733),8⟩,⟨(4722,4735),16⟩,⟨(4754,4765),5⟩,⟨(4756,4767),8⟩,⟨(4858,4874),1⟩,⟨(4892,4906),1⟩,⟨(4908,4924),4⟩,⟨(4942,4956),2⟩,⟨(4956,4972),1⟩,⟨(4962,4972),3⟩,⟨(4990,5004),1⟩,⟨(5008,5018),3⟩,⟨(5010,5020),10⟩,⟨(5056,5066),10⟩,⟨(5162,5177),4⟩,⟨(5194,5207),2⟩,⟨(5196,5209),6⟩,⟨(5208,5223),4⟩,⟨(5210,5225),2⟩,⟨(5242,5255),12⟩,⟨(5244,5257),12⟩,⟨(5258,5273),6⟩,⟨(5290,5303),8⟩,⟨(5292,5305),16⟩,⟨(5394,5412),1⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5444,5462),3⟩,⟨(5478,5494),2⟩,⟨(5492,5510),2⟩,⟨(5580,5590),1⟩,⟨(5626,5636),1⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 3063 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3063 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3019
