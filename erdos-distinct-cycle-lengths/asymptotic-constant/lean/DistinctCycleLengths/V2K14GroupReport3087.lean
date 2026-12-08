module
public import DistinctCycleLengths.V2K14GroupEvidence3087
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3087
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1011,1014),2⟩,⟨(1110,1116),1⟩,⟨(1448,1453),2⟩,⟨(1786,1790),1⟩,⟨(1794,1799),6⟩,⟨(1818,1822),10⟩,⟨(1842,1845),4⟩,⟨(2370,2373),2⟩,⟨(2394,2396),8⟩,⟨(2408,2414),5⟩,⟨(2418,2419),6⟩,⟨(2432,2437),8⟩,⟨(2707,2711),4⟩,⟨(2731,2734),16⟩,⟨(2755,2757),12⟩,⟨(2974,2983),6⟩,⟨(2984,2988),4⟩,⟨(2998,3006),5⟩,⟨(3008,3011),12⟩,⟨(3022,3029),16⟩,⟨(3044,3049),2⟩,⟨(3046,3052),15⟩,⟨(3068,3072),8⟩,⟨(3070,3075),2⟩,⟨(3092,3095),6⟩,⟨(3321,3326),8⟩,⟨(3345,3349),24⟩,⟨(3550,3557),2⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3574,3580),4⟩,⟨(3588,3598),5⟩,⟨(3598,3603),24⟩,⟨(3612,3621),4⟩,⟨(3622,3626),40⟩,⟨(3636,3644),9⟩,⟨(3646,3649),10⟩,⟨(3658,3664),4⟩,⟨(3660,3667),6⟩,⟨(3682,3687),12⟩,⟨(3887,3895),4⟩,⟨(3911,3918),8⟩,⟨(3935,3941),48⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3959,3964),80⟩,⟨(3983,3987),20⟩,⟨(4130,4144),1⟩,⟨(4164,4172),4⟩,⟨(4188,4195),6⟩,⟨(4202,4213),4⟩,⟨(4212,4218),24⟩,⟨(4224,4233),2⟩,⟨(4236,4241),30⟩,⟨(4248,4256),4⟩,⟨(4250,4259),2⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4272,4279),24⟩,⟨(4274,4282),1⟩,⟨(4296,4302),40⟩,⟨(4320,4325),10⟩,⟨(4501,4510),8⟩,⟨(4525,4533),12⟩,⟨(4549,4556),48⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4573,4579),60⟩,⟨(4778,4787),6⟩,⟨(4826,4833),10⟩,⟨(4838,4848),4⟩,⟨(4850,4856),12⟩,⟨(4862,4871),6⟩,⟨(4874,4879),4⟩,⟨(4886,4894),24⟩,⟨(4910,4917),30⟩,⟨(5115,5125),12⟩,⟨(5163,5171),20⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5187,5194),24⟩,⟨(5211,5217),8⟩,⟨(5452,5463),6⟩,⟨(5500,5509),10⟩,⟨(5524,5532),12⟩,⟨(5548,5555),4⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 3131 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3131 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3087
