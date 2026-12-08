module
public import DistinctCycleLengths.V2K14GroupEvidence2874
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2874
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1415,1445),7⟩,⟨(1427,1445),1⟩,⟨(1439,1445),3⟩,⟨(1445,1451),1⟩,⟨(2264,2312),11⟩,⟨(2276,2312),3⟩,⟨(2288,2312),11⟩,⟨(2300,2312),5⟩,⟨(2547,2601),5⟩,⟨(2559,2601),3⟩,⟨(2571,2601),9⟩,⟨(2583,2601),3⟩,⟨(2830,2890),7⟩,⟨(2842,2890),9⟩,⟨(2854,2890),13⟩,⟨(2866,2890),3⟩,⟨(2878,2890),4⟩,⟨(3113,3179),26⟩,⟨(3125,3179),22⟩,⟨(3137,3179),38⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3149,3179),18⟩,⟨(3161,3179),12⟩,⟨(3173,3179),4⟩,⟨(3396,3468),19⟩,⟨(3408,3468),17⟩,⟨(3420,3468),31⟩,⟨(3432,3468),17⟩,⟨(3444,3468),10⟩,⟨(3456,3468),6⟩,⟨(3679,3757),9⟩,⟨(3691,3757),11⟩,⟨(3703,3757),15⟩,⟨(3715,3757),13⟩,⟨(3727,3757),10⟩,⟨(3739,3757),2⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3962,4046),26⟩,⟨(3974,4046),24⟩,⟨(3986,4046),44⟩,⟨(3998,4046),48⟩,⟨(4010,4046),26⟩,⟨(4022,4046),12⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4245,4335),23⟩,⟨(4257,4335),19⟩,⟨(4269,4335),45⟩,⟨(4281,4335),51⟩,⟨(4293,4335),22⟩,⟨(4305,4335),20⟩,⟨(4528,4624),7⟩,⟨(4540,4624),11⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4552,4624),21⟩,⟨(4564,4624),27⟩,⟨(4576,4624),14⟩,⟨(4588,4624),10⟩,⟨(4811,4913),15⟩,⟨(4823,4913),21⟩,⟨(4835,4913),33⟩,⟨(4847,4913),51⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4859,4913),30⟩,⟨(4871,4913),30⟩,⟨(5094,5202),11⟩,⟨(5106,5202),10⟩,⟨(5118,5202),24⟩,⟨(5130,5202),38⟩,⟨(5142,5202),17⟩,⟨(5154,5202),30⟩,⟨(5660,5780),1⟩,⟨(5672,5780),3⟩,⟨(5684,5780),4⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5696,5780),8⟩,⟨(5708,5780),5⟩,⟨(5720,5780),9⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2918 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2918 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2874
