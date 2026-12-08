module
public import DistinctCycleLengths.V2K14GroupEvidence2975
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2975
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1405,1410),8⟩,⟨(1453,1458),3⟩,⟨(1545,1550),1⟩,⟨(2248,2256),14⟩,⟨(2296,2304),12⟩,⟨(2388,2396),4⟩,⟨(2529,2538),9⟩,⟨(2577,2586),8⟩,⟨(2669,2678),2⟩,⟨(2717,2726),1⟩,⟨(2810,2820),14⟩,⟨(2858,2868),16⟩,⟨(2950,2960),4⟩,⟨(2998,3008),2⟩,⟨(3091,3102),39⟩,⟨(3139,3150),59⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3231,3242),15⟩,⟨(3279,3290),7⟩,⟨(3372,3384),32⟩,⟨(3420,3432),48⟩,⟨(3512,3524),8⟩,⟨(3560,3572),12⟩,⟨(3653,3666),19⟩,⟨(3701,3714),28⟩,⟨(3793,3806),2⟩,⟨(3841,3854),11⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3934,3948),38⟩,⟨(3982,3996),100⟩,⟨(4074,4088),16⟩,⟨(4122,4136),26⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4215,4230),35⟩,⟨(4263,4278),100⟩,⟨(4355,4370),10⟩,⟨(4403,4418),35⟩,⟨(4496,4512),14⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4544,4560),52⟩,⟨(4636,4652),4⟩,⟨(4684,4700),20⟩,⟨(4777,4794),14⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4825,4842),115⟩,⟨(4917,4934),13⟩,⟨(4965,4982),38⟩,⟨(5058,5076),9⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5106,5124),82⟩,⟨(5198,5216),4⟩,⟨(5246,5264),35⟩,⟨(5668,5688),20⟩,⟨(5808,5828),10⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 3019 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3019 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2975
