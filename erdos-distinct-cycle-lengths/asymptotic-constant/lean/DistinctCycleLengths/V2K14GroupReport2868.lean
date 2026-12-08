module
public import DistinctCycleLengths.V2K14GroupEvidence2868
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2868
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1138,1140),6⟩,⟨(1665,1670),4⟩,⟨(1686,1690),6⟩,⟨(2234,2240),6⟩,⟨(2255,2260),24⟩,⟨(2276,2280),4⟩,⟨(2740,2750),2⟩,⟨(2782,2790),6⟩,⟨(2803,2810),32⟩,⟨(2824,2830),8⟩,⟨(2845,2850),4⟩,⟨(3330,3340),64⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3351,3360),36⟩,⟨(3372,3380),12⟩,⟨(3393,3400),32⟩,⟨(3878,3890),6⟩,⟨(3899,3910),40⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3920,3930),180⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3941,3950),56⟩,⟨(4426,4440),6⟩,⟨(4447,4460),44⟩,⟨(4468,4480),6⟩,⟨(4489,4500),80⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4510,4520),120⟩,⟨(4531,4540),4⟩,⟨(4974,4990),6⟩,⟨(5016,5030),4⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5037,5050),104⟩,⟨(5079,5090),8⟩,⟨(5100,5110),34⟩,⟨(5522,5540),6⟩,⟨(5564,5580),2⟩,⟨(5627,5640),12⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 2912 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2912 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2868
