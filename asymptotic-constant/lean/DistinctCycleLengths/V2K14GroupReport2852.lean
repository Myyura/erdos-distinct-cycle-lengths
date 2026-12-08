module
public import DistinctCycleLengths.V2K14GroupEvidence2852
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2852
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1114,1116),6⟩,⟨(1664,1668),6⟩,⟨(1939,1944),16⟩,⟨(2214,2220),6⟩,⟨(2228,2232),4⟩,⟨(2489,2496),8⟩,⟨(2503,2508),16⟩,⟨(2750,2760),2⟩,⟨(2764,2772),6⟩,⟨(2778,2784),8⟩,⟨(3039,3048),8⟩,⟨(3053,3060),48⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3314,3324),68⟩,⟨(3328,3336),12⟩,⟨(3589,3600),8⟩,⟨(3603,3612),64⟩,⟨(3617,3624),8⟩,⟨(3864,3876),6⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3878,3888),172⟩,⟨(4139,4152),8⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4153,4164),80⟩,⟨(4167,4176),24⟩,⟨(4414,4428),6⟩,⟨(4428,4440),6⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4442,4452),132⟩,⟨(4689,4704),16⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4703,4716),96⟩,⟨(4717,4728),40⟩,⟨(4964,4980),6⟩,⟨(4978,4992),4⟩,⟨(5006,5016),26⟩,⟨(5253,5268),16⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5267,5280),56⟩,⟨(5514,5532),6⟩,⟨(5528,5544),2⟩,⟨(5570,5580),2⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2896 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2896 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2852
