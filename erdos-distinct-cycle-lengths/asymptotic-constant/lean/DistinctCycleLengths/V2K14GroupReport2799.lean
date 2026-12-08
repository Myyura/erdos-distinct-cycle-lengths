module
public import DistinctCycleLengths.V2K14GroupEvidence2799
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2799
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1430,1435),10⟩,⟨(1491,1495),2⟩,⟨(2288,2296),22⟩,⟨(2349,2356),8⟩,⟨(2574,2583),14⟩,⟨(2635,2643),6⟩,⟨(2860,2870),24⟩,⟨(2921,2930),12⟩,⟨(3146,3157),76⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3207,3217),44⟩,⟨(3432,3444),60⟩,⟨(3493,3504),40⟩,⟨(3718,3731),34⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3779,3791),26⟩,⟨(4004,4018),96⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4065,4078),84⟩,⟨(4290,4305),90⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4351,4365),90⟩,⟨(4576,4592),42⟩,⟨(4637,4652),48⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4862,4879),78⟩,⟨(4923,4939),102⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5148,5166),52⟩,⟨(5209,5226),78⟩,⟨(5720,5740),10⟩,⟨(5781,5800),20⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2843 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2843 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2799
