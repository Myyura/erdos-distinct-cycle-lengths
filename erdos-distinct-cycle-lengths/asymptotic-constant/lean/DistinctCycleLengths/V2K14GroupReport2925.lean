module
public import DistinctCycleLengths.V2K14GroupEvidence2925
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2925
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1144,1156),1⟩,⟨(1168,1180),1⟩,⟨(1406,1445),1⟩,⟨(1430,1445),7⟩,⟨(1644,1710),1⟩,⟨(1644,1734),1⟩,⟨(2002,2023),2⟩,⟨(2002,2047),1⟩,⟨(2026,2047),1⟩,⟨(2192,2288),1⟩,⟨(2216,2288),1⟩,⟨(2216,2312),1⟩,⟨(2240,2312),1⟩,⟨(2264,2312),3⟩,⟨(2288,2312),13⟩,⟨(2288,2336),1⟩,⟨(2502,2577),5⟩,⟨(2502,2601),3⟩,⟨(2526,2601),2⟩,⟨(2550,2601),2⟩,⟨(2574,2601),7⟩,⟨(2574,2625),1⟩,⟨(2764,2866),1⟩,⟨(2788,2866),7⟩,⟨(2788,2890),5⟩,⟨(2812,2890),3⟩,⟨(2836,2890),6⟩,⟨(2860,2890),14⟩,⟨(2860,2914),7⟩,⟨(2884,2914),2⟩,⟨(3050,3155),4⟩,⟨(3074,3155),16⟩,⟨(3074,3179),9⟩,⟨(3098,3179),11⟩,⟨(3122,3179),15⟩,⟨(3146,3179),30⟩,⟨(3146,3203),8⟩,⟨(3170,3203),1⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3336,3444),5⟩,⟨(3360,3444),24⟩,⟨(3360,3468),10⟩,⟨(3384,3468),19⟩,⟨(3408,3468),11⟩,⟨(3432,3468),16⟩,⟨(3432,3492),4⟩,⟨(3456,3492),1⟩,⟨(3622,3733),9⟩,⟨(3646,3733),17⟩,⟨(3646,3757),12⟩,⟨(3670,3757),14⟩,⟨(3694,3757),14⟩,⟨(3718,3757),14⟩,⟨(3718,3781),16⟩,⟨(3742,3781),8⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3908,4022),15⟩,⟨(3932,4022),20⟩,⟨(3932,4046),17⟩,⟨(3956,4046),18⟩,⟨(3980,4046),26⟩,⟨(4004,4046),27⟩,⟨(4004,4070),19⟩,⟨(4028,4070),8⟩,⟨(4194,4311),16⟩,⟨(4218,4311),30⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4218,4335),17⟩,⟨(4242,4335),29⟩,⟨(4266,4335),17⟩,⟨(4290,4335),11⟩,⟨(4290,4359),12⟩,⟨(4314,4359),6⟩,⟨(4480,4600),21⟩,⟨(4504,4600),20⟩,⟨(4504,4624),21⟩,⟨(4528,4624),20⟩,⟨(4552,4624),20⟩,⟨(4576,4624),6⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4576,4648),31⟩,⟨(4600,4648),15⟩,⟨(4766,4889),27⟩,⟨(4790,4889),16⟩,⟨(4790,4913),21⟩,⟨(4814,4913),22⟩,⟨(4838,4913),21⟩,⟨(4862,4913),9⟩,⟨(4862,4937),23⟩,⟨(4886,4937),11⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5052,5178),22⟩,⟨(5076,5178),14⟩,⟨(5076,5202),12⟩,⟨(5100,5202),24⟩,⟨(5148,5226),4⟩,⟨(5172,5226),4⟩,⟨(5338,5467),13⟩,⟨(5362,5491),7⟩,⟨(5386,5491),6⟩,⟨(5410,5491),4⟩,⟨(5434,5515),13⟩,⟨(5458,5515),9⟩,⟨(5624,5756),6⟩,⟨(5648,5780),4⟩,⟨(5672,5780),2⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 2969 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2969 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2925
