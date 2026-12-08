module
public import DistinctCycleLengths.V2K14GroupEvidence2834
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2834
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1110,1112),6⟩,⟨(1643,1652),2⟩,⟨(1654,1660),6⟩,⟨(1926,1934),8⟩,⟨(2198,2208),6⟩,⟨(2209,2216),12⟩,⟨(2220,2224),4⟩,⟨(2470,2482),4⟩,⟨(2492,2498),8⟩,⟨(2742,2756),6⟩,⟨(2753,2764),16⟩,⟨(2764,2772),8⟩,⟨(2775,2780),2⟩,⟨(3003,3022),16⟩,⟨(3014,3030),4⟩,⟨(3036,3046),24⟩,⟨(3286,3304),9⟩,⟨(3297,3312),18⟩,⟨(3308,3320),12⟩,⟨(3319,3328),16⟩,⟨(3558,3578),4⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3569,3586),120⟩,⟨(3580,3594),32⟩,⟨(3602,3610),4⟩,⟨(3830,3852),6⟩,⟨(3841,3860),20⟩,⟨(3852,3868),8⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3863,3876),28⟩,⟨(4102,4126),4⟩,⟨(4124,4142),40⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4135,4150),168⟩,⟨(4146,4158),12⟩,⟨(4363,4392),2⟩,⟨(4374,4400),6⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4385,4408),22⟩,⟨(4396,4416),6⟩,⟨(4407,4424),40⟩,⟨(4429,4440),2⟩,⟨(4668,4690),48⟩,⟨(4690,4706),20⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4701,4714),72⟩,⟨(4918,4948),6⟩,⟨(4929,4956),12⟩,⟨(4940,4964),4⟩,⟨(4951,4972),52⟩,⟨(4973,4988),4⟩,⟨(5234,5254),28⟩,⟨(5267,5278),8⟩,⟨(5440,5480),1⟩,⟨(5462,5496),6⟩,⟨(5484,5512),2⟩,⟨(5495,5520),2⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5517,5536),6⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2878 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2878 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2834
