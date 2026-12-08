module
public import DistinctCycleLengths.V2K14GroupEvidence2963
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2963
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1446,1451),1⟩,⟨(1746,1776),4⟩,⟨(1748,1766),1⟩,⟨(1752,1758),6⟩,⟨(1772,1778),1⟩,⟨(1793,1799),5⟩,⟨(2030,2061),4⟩,⟨(2049,2054),3⟩,⟨(2332,2360),3⟩,⟨(2336,2344),7⟩,⟨(2356,2364),1⟩,⟨(2373,2401),2⟩,⟨(2377,2385),3⟩,⟨(2614,2623),3⟩,⟨(2614,2647),5⟩,⟨(2623,2662),1⟩,⟨(2635,2638),13⟩,⟨(2647,2662),4⟩,⟨(2655,2664),1⟩,⟨(2655,2688),3⟩,⟨(2676,2679),3⟩,⟨(2688,2703),1⟩,⟨(2892,2926),2⟩,⟨(2916,2938),5⟩,⟨(2918,2944),12⟩,⟨(2920,2930),14⟩,⟨(2940,2950),2⟩,⟨(2959,2985),6⟩,⟨(2961,2971),10⟩,⟨(2981,2991),1⟩,⟨(3198,3209),6⟩,⟨(3198,3233),12⟩,⟨(3209,3246),2⟩,⟨(3221,3222),30⟩,⟨(3233,3246),5⟩,⟨(3239,3250),3⟩,⟨(3239,3274),10⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3262,3263),11⟩,⟨(3274,3287),2⟩,⟨(3492,3552),5⟩,⟨(3500,3524),9⟩,⟨(3504,3516),16⟩,⟨(3504,3528),20⟩,⟨(3517,3553),1⟩,⟨(3524,3536),4⟩,⟨(3533,3593),1⟩,⟨(3541,3565),5⟩,⟨(3545,3557),13⟩,⟨(3545,3569),14⟩,⟨(3565,3577),3⟩,⟨(3782,3795),12⟩,⟨(3782,3819),11⟩,⟨(3795,3830),8⟩,⟨(3806,3807),35⟩,⟨(3819,3830),12⟩,⟨(3823,3836),8⟩,⟨(3823,3860),10⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3836,3871),4⟩,⟨(3847,3848),43⟩,⟨(3860,3871),8⟩,⟨(4060,4098),12⟩,⟨(4078,4136),5⟩,⟨(4084,4110),23⟩,⟨(4088,4102),9⟩,⟨(4090,4112),29⟩,⟨(4101,4139),3⟩,⟨(4108,4122),12⟩,⟨(4119,4177),3⟩,⟨(4125,4151),13⟩,⟨(4129,4143),14⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4131,4153),24⟩,⟨(4149,4163),5⟩,⟨(4366,4381),10⟩,⟨(4366,4405),19⟩,⟨(4381,4414),14⟩,⟨(4390,4393),63⟩,⟨(4405,4414),12⟩,⟨(4407,4422),12⟩,⟨(4407,4446),18⟩,⟨(4422,4455),8⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4431,4434),56⟩,⟨(4446,4455),15⟩,⟨(4644,4684),8⟩,⟨(4664,4720),17⟩,⟨(4668,4696),26⟩,⟨(4672,4688),3⟩,⟨(4676,4696),19⟩,⟨(4685,4725),10⟩,⟨(4692,4708),14⟩,⟨(4705,4761),13⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4709,4737),34⟩,⟨(4713,4729),5⟩,⟨(4717,4737),26⟩,⟨(4733,4749),13⟩,⟨(4950,4967),10⟩,⟨(4950,4991),3⟩,⟨(4967,4998),17⟩,⟨(4974,4979),46⟩,⟨(4991,4998),16⟩,⟨(4991,5008),13⟩,⟨(4991,5032),6⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5008,5039),23⟩,⟨(5015,5020),56⟩,⟨(5032,5039),17⟩,⟨(5228,5270),17⟩,⟨(5250,5304),6⟩,⟨(5252,5282),18⟩,⟨(5262,5280),5⟩,⟨(5269,5311),17⟩,⟨(5276,5294),6⟩,⟨(5291,5345),14⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(5293,5323),28⟩,⟨(5303,5321),10⟩,⟨(5317,5335),10⟩,⟨(5553,5582),7⟩,⟨(5558,5565),9⟩,⟨(5575,5594),1⟩,⟨(5577,5582),5⟩,⟨(5594,5623),13⟩,⟨(5599,5606),16⟩,⟨(5618,5623),7⟩,⟨(5836,5868),4⟩,⟨(5836,5888),4⟩,⟨(5853,5897),1⟩,⟨(5860,5880),2⟩,⟨(5877,5909),6⟩,⟨(5877,5929),4⟩,⟨(5901,5921),3⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7]
theorem source_report : report = MovingHistogram.lookup 3007 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3007 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2963
