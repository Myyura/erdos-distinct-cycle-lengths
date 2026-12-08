module
public import DistinctCycleLengths.V2K14GroupEvidence3088
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3088
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1011,1014),2⟩,⟨(1110,1116),1⟩,⟨(1448,1453),2⟩,⟨(1786,1790),1⟩,⟨(1794,1799),6⟩,⟨(1818,1822),10⟩,⟨(1842,1845),4⟩,⟨(2368,2375),2⟩,⟨(2392,2398),8⟩,⟨(2408,2414),5⟩,⟨(2416,2421),6⟩,⟨(2432,2437),8⟩,⟨(2706,2712),4⟩,⟨(2730,2735),16⟩,⟨(2754,2758),12⟩,⟨(2974,2983),6⟩,⟨(2982,2990),4⟩,⟨(2998,3006),5⟩,⟨(3006,3013),12⟩,⟨(3022,3029),16⟩,⟨(3044,3049),2⟩,⟨(3046,3052),15⟩,⟨(3068,3072),8⟩,⟨(3070,3075),2⟩,⟨(3092,3095),6⟩,⟨(3320,3327),8⟩,⟨(3344,3350),24⟩,⟨(3548,3559),2⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3572,3582),4⟩,⟨(3588,3598),5⟩,⟨(3596,3605),24⟩,⟨(3612,3621),4⟩,⟨(3620,3628),40⟩,⟨(3636,3644),9⟩,⟨(3644,3651),10⟩,⟨(3658,3664),4⟩,⟨(3660,3667),6⟩,⟨(3682,3687),12⟩,⟨(3886,3896),4⟩,⟨(3910,3919),8⟩,⟨(3934,3942),48⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3958,3965),80⟩,⟨(3982,3988),20⟩,⟨(4130,4144),1⟩,⟨(4162,4174),4⟩,⟨(4186,4197),6⟩,⟨(4202,4213),4⟩,⟨(4210,4220),24⟩,⟨(4224,4233),2⟩,⟨(4234,4243),30⟩,⟨(4248,4256),4⟩,⟨(4250,4259),2⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4272,4279),24⟩,⟨(4274,4282),1⟩,⟨(4296,4302),40⟩,⟨(4320,4325),10⟩,⟨(4500,4511),8⟩,⟨(4524,4534),12⟩,⟨(4548,4557),48⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4572,4580),60⟩,⟨(4776,4789),6⟩,⟨(4824,4835),10⟩,⟨(4838,4848),4⟩,⟨(4848,4858),12⟩,⟨(4862,4871),6⟩,⟨(4872,4881),4⟩,⟨(4886,4894),24⟩,⟨(4910,4917),30⟩,⟨(5114,5126),12⟩,⟨(5162,5172),20⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5186,5195),24⟩,⟨(5210,5218),8⟩,⟨(5452,5463),6⟩,⟨(5500,5509),10⟩,⟨(5524,5532),12⟩,⟨(5548,5555),4⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 3132 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3132 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3088
