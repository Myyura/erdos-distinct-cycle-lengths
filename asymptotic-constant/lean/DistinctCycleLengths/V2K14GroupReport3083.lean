module
public import DistinctCycleLengths.V2K14GroupEvidence3083
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3083
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1011,1014),2⟩,⟨(1110,1116),1⟩,⟨(1448,1453),2⟩,⟨(1786,1790),1⟩,⟨(1806,1812),20⟩,⟨(2398,2405),16⟩,⟨(2408,2416),13⟩,⟨(2736,2742),32⟩,⟨(3000,3009),16⟩,⟨(3010,3020),44⟩,⟨(3074,3079),16⟩,⟨(3338,3346),32⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3602,3613),80⟩,⟨(3612,3624),24⟩,⟨(3676,3683),16⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3940,3950),160⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4204,4217),64⟩,⟨(4214,4228),8⟩,⟨(4278,4287),80⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4542,4554),128⟩,⟨(4806,4821),32⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4880,4891),64⟩,⟨(5144,5158),64⟩,⟨(5482,5495),32⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 3127 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3127 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3083
