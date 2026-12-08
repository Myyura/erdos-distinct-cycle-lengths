module
public import DistinctCycleLengths.V2K14GroupEvidence2884
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2884
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1430,1435),7⟩,⟨(1454,1459),2⟩,⟨(1478,1483),1⟩,⟨(1740,1746),2⟩,⟨(2026,2033),3⟩,⟨(2074,2081),1⟩,⟨(2288,2296),13⟩,⟨(2312,2320),7⟩,⟨(2336,2344),3⟩,⟨(2360,2368),1⟩,⟨(2574,2583),8⟩,⟨(2598,2607),14⟩,⟨(2622,2631),4⟩,⟨(2860,2870),12⟩,⟨(2884,2894),21⟩,⟨(2908,2918),13⟩,⟨(2932,2942),3⟩,⟨(3146,3157),33⟩,⟨(3170,3181),27⟩,⟨(3194,3205),25⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3218,3229),5⟩,⟨(3432,3444),22⟩,⟨(3456,3468),44⟩,⟨(3480,3492),22⟩,⟨(3504,3516),6⟩,⟨(3718,3731),10⟩,⟨(3742,3755),56⟩,⟨(3766,3779),30⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3790,3803),16⟩,⟨(4004,4018),26⟩,⟨(4028,4042),58⟩,⟨(4052,4066),48⟩,⟨(4076,4090),22⟩,⟨(4290,4305),20⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4314,4329),73⟩,⟨(4338,4353),54⟩,⟨(4362,4377),19⟩,⟨(4576,4592),9⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4600,4616),63⟩,⟨(4624,4640),74⟩,⟨(4648,4664),29⟩,⟨(4862,4879),13⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4886,4903),46⟩,⟨(4910,4927),71⟩,⟨(4934,4951),34⟩,⟨(5148,5166),6⟩,⟨(5172,5190),40⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5196,5214),40⟩,⟨(5220,5238),22⟩,⟨(5458,5477),15⟩,⟨(5482,5501),26⟩,⟨(5506,5525),15⟩,⟨(5744,5764),6⟩,⟨(5768,5788),6⟩,⟨(5792,5812),6⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2928 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2928 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2884
