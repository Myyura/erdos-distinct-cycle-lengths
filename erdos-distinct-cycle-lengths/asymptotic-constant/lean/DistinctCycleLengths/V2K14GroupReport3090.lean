module
public import DistinctCycleLengths.V2K14GroupEvidence3090
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3090
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1023,1026),2⟩,⟨(1122,1124),1⟩,⟨(1463,1466),2⟩,⟨(1804,1808),1⟩,⟨(1806,1812),20⟩,⟨(2407,2414),16⟩,⟨(2408,2416),13⟩,⟨(2748,2756),32⟩,⟨(3009,3018),16⟩,⟨(3010,3020),44⟩,⟨(3089,3098),16⟩,⟨(3350,3360),32⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3611,3622),80⟩,⟨(3612,3624),24⟩,⟨(3691,3702),16⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3952,3964),160⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4213,4226),64⟩,⟨(4214,4228),8⟩,⟨(4293,4306),80⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4554,4568),128⟩,⟨(4815,4830),32⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4895,4910),64⟩,⟨(5156,5172),64⟩,⟨(5497,5514),32⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 3134 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3134 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3090
