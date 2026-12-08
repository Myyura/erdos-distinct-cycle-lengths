module
public import DistinctCycleLengths.V2K14GroupEvidence2907
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2907
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1136,1140),2⟩,⟨(1137,1140),1⟩,⟨(1422,1423),1⟩,⟨(1422,1424),2⟩,⟨(1423,1425),1⟩,⟨(1704,1710),2⟩,⟨(1706,1708),2⟩,⟨(1707,1709),1⟩,⟨(1989,1994),2⟩,⟨(1990,1994),3⟩,⟨(1990,1995),1⟩,⟨(1991,1992),2⟩,⟨(1991,1995),2⟩,⟨(2273,2280),1⟩,⟨(2273,2281),1⟩,⟨(2274,2278),4⟩,⟨(2275,2278),5⟩,⟨(2275,2279),1⟩,⟨(2276,2279),2⟩,⟨(2557,2564),1⟩,⟨(2558,2564),5⟩,⟨(2558,2565),3⟩,⟨(2559,2562),9⟩,⟨(2559,2565),3⟩,⟨(2560,2562),5⟩,⟨(2560,2563),1⟩,⟨(2841,2850),1⟩,⟨(2841,2851),2⟩,⟨(2842,2848),10⟩,⟨(2842,2850),1⟩,⟨(2842,2851),2⟩,⟨(2843,2848),6⟩,⟨(2843,2849),4⟩,⟨(2843,2851),1⟩,⟨(2844,2846),2⟩,⟨(2844,2848),2⟩,⟨(2844,2849),1⟩,⟨(2845,2846),2⟩,⟨(2845,2849),3⟩,⟨(3125,3134),3⟩,⟨(3126,3134),5⟩,⟨(3126,3135),6⟩,⟨(3127,3132),21⟩,⟨(3127,3134),1⟩,⟨(3127,3135),8⟩,⟨(3128,3132),14⟩,⟨(3128,3133),7⟩,⟨(3128,3135),1⟩,⟨(3129,3133),5⟩,⟨(3410,3418),10⟩,⟨(3410,3420),1⟩,⟨(3410,3421),5⟩,⟨(3411,3418),11⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3411,3419),8⟩,⟨(3411,3421),3⟩,⟨(3412,3416),15⟩,⟨(3412,3418),2⟩,⟨(3412,3419),16⟩,⟨(3413,3416),17⟩,⟨(3413,3419),3⟩,⟨(3414,3416),2⟩,⟨(3414,3417),6⟩,⟨(3415,3417),2⟩,⟨(3693,3704),4⟩,⟨(3694,3704),5⟩,⟨(3694,3705),7⟩,⟨(3695,3702),17⟩,⟨(3695,3704),3⟩,⟨(3695,3705),12⟩,⟨(3696,3702),21⟩,⟨(3696,3703),13⟩,⟨(3696,3705),3⟩,⟨(3697,3700),2⟩,⟨(3697,3702),7⟩,⟨(3697,3703),12⟩,⟨(3698,3700),2⟩,⟨(3698,3703),6⟩,⟨(3699,3700),2⟩,⟨(3699,3701),2⟩,⟨(3700,3701),2⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3978,3988),7⟩,⟨(3978,3991),2⟩,⟨(3979,3988),14⟩,⟨(3979,3989),12⟩,⟨(3979,3991),2⟩,⟨(3980,3986),18⟩,⟨(3980,3988),6⟩,⟨(3980,3989),17⟩,⟨(3981,3986),26⟩,⟨(3981,3987),7⟩,⟨(3981,3989),9⟩,⟨(3982,3986),5⟩,⟨(3982,3987),13⟩,⟨(3983,3987),3⟩,⟨(4261,4274),3⟩,⟨(4262,4274),4⟩,⟨(4262,4275),1⟩,⟨(4263,4272),13⟩,⟨(4263,4274),3⟩,⟨(4263,4275),6⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4264,4272),33⟩,⟨(4264,4273),24⟩,⟨(4264,4275),4⟩,⟨(4265,4270),4⟩,⟨(4265,4272),14⟩,⟨(4265,4273),27⟩,⟨(4266,4270),12⟩,⟨(4266,4271),2⟩,⟨(4266,4273),10⟩,⟨(4267,4270),4⟩,⟨(4267,4271),5⟩,⟨(4268,4271),3⟩,⟨(4546,4558),2⟩,⟨(4547,4558),11⟩,⟨(4547,4559),7⟩,⟨(4548,4556),21⟩,⟨(4548,4558),5⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4548,4559),16⟩,⟨(4549,4556),33⟩,⟨(4549,4557),14⟩,⟨(4549,4559),8⟩,⟨(4550,4556),12⟩,⟨(4550,4557),32⟩,⟨(4551,4557),10⟩,⟨(4829,4844),1⟩,⟨(4830,4844),3⟩,⟨(4831,4842),3⟩,⟨(4831,4844),1⟩,⟨(4831,4845),3⟩,⟨(4832,4842),25⟩,⟨(4832,4843),14⟩,⟨(4832,4845),2⟩,⟨(4833,4840),8⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4833,4842),18⟩,⟨(4833,4843),32⟩,⟨(4834,4840),12⟩,⟨(4834,4841),5⟩,⟨(4834,4843),10⟩,⟨(4835,4840),9⟩,⟨(4835,4841),8⟩,⟨(4836,4841),5⟩,⟨(5115,5128),3⟩,⟨(5115,5129),2⟩,⟨(5116,5126),6⟩,⟨(5116,5128),3⟩,⟨(5116,5129),6⟩,⟨(5117,5126),14⟩,⟨(5117,5127),15⟩,⟨(5117,5129),6⟩,⟨(5118,5126),11⟩,⟨(5118,5127),25⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5119,5127),13⟩,⟨(5398,5414),1⟩,⟨(5399,5415),1⟩,⟨(5400,5412),1⟩,⟨(5400,5413),3⟩,⟨(5401,5410),1⟩,⟨(5401,5412),8⟩,⟨(5401,5413),8⟩,⟨(5402,5410),9⟩,⟨(5402,5411),9⟩,⟨(5402,5413),2⟩,⟨(5403,5410),5⟩,⟨(5403,5411),10⟩,⟨(5404,5411),2⟩,⟨(5685,5696),3⟩,⟨(5686,5696),3⟩,⟨(5686,5697),7⟩,⟨(5687,5697),5⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2951 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2951 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2907
