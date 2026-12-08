module
public import DistinctCycleLengths.V2K14GroupEvidence2997
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2997
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1424,1430),4⟩,⟨(1448,1455),8⟩,⟨(2264,2273),4⟩,⟨(2288,2298),8⟩,⟨(2312,2323),12⟩,⟨(2336,2348),6⟩,⟨(2568,2579),4⟩,⟨(2592,2604),12⟩,⟨(2616,2629),4⟩,⟨(2848,2860),8⟩,⟨(2872,2885),12⟩,⟨(2896,2910),12⟩,⟨(2920,2935),4⟩,⟨(3104,3116),4⟩,⟨(3128,3141),12⟩,⟨(3152,3166),28⟩,⟨(3176,3191),52⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3200,3216),24⟩,⟨(3408,3422),2⟩,⟨(3432,3447),24⟩,⟨(3456,3472),48⟩,⟨(3480,3497),24⟩,⟨(3504,3522),2⟩,⟨(3688,3703),4⟩,⟨(3712,3728),12⟩,⟨(3736,3753),12⟩,⟨(3760,3778),24⟩,⟨(3784,3803),8⟩,⟨(3944,3959),4⟩,⟨(3968,3984),12⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3992,4009),16⟩,⟨(4016,4034),32⟩,⟨(4040,4059),68⟩,⟨(4064,4084),40⟩,⟨(4088,4109),8⟩,⟨(4248,4265),4⟩,⟨(4272,4290),16⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4296,4315),32⟩,⟨(4320,4340),64⟩,⟨(4344,4365),52⟩,⟨(4368,4390),12⟩,⟨(4528,4546),2⟩,⟨(4552,4571),4⟩,⟨(4576,4596),16⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4600,4621),28⟩,⟨(4624,4646),22⟩,⟨(4648,4671),16⟩,⟨(4672,4696),2⟩,⟨(4784,4802),4⟩,⟨(4832,4852),8⟩,⟨(4856,4877),40⟩,⟨(4880,4902),24⟩,⟨(4904,4927),32⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4928,4952),56⟩,⟨(4952,4977),16⟩,⟨(5112,5133),8⟩,⟨(5136,5158),18⟩,⟨(5160,5183),16⟩,⟨(5184,5208),30⟩,⟨(5208,5233),40⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5232,5258),18⟩,⟨(5600,5620),1⟩,⟨(5696,5720),4⟩,⟨(5720,5745),4⟩,⟨(5744,5770),2⟩,⟨(5768,5795),8⟩,⟨(5792,5820),5⟩,⟨(5816,5845),4⟩,⟨(5840,5870),2⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 3041 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3041 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2997
