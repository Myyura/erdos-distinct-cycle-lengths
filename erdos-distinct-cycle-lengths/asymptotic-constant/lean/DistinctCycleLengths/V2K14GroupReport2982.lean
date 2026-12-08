module
public import DistinctCycleLengths.V2K14GroupEvidence2982
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2982
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1097,1132),1⟩,⟨(1120,1124),4⟩,⟨(1400,1405),2⟩,⟨(1412,1417),1⟩,⟨(1659,1692),1⟩,⟨(1664,1692),1⟩,⟨(1680,1681),1⟩,⟨(1680,1686),1⟩,⟨(1692,1698),1⟩,⟨(1960,1967),4⟩,⟨(1972,1979),1⟩,⟨(2226,2252),4⟩,⟨(2240,2243),4⟩,⟨(2252,2260),6⟩,⟨(2502,2532),2⟩,⟨(2507,2532),3⟩,⟨(2519,2544),2⟩,⟨(2520,2524),3⟩,⟨(2520,2529),8⟩,⟨(2532,2541),4⟩,⟨(2788,2812),3⟩,⟨(2800,2805),4⟩,⟨(2800,2810),14⟩,⟨(2800,2824),5⟩,⟨(2812,2817),5⟩,⟨(2812,2822),6⟩,⟨(3064,3092),6⟩,⟨(3069,3092),13⟩,⟨(3080,3086),11⟩,⟨(3080,3091),16⟩,⟨(3081,3104),7⟩,⟨(3092,3098),12⟩,⟨(3092,3103),14⟩,⟨(3345,3372),7⟩,⟨(3350,3372),12⟩,⟨(3357,3384),3⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3360,3367),11⟩,⟨(3360,3372),12⟩,⟨(3362,3384),11⟩,⟨(3372,3379),12⟩,⟨(3372,3384),9⟩,⟨(3626,3652),10⟩,⟨(3631,3652),22⟩,⟨(3638,3664),5⟩,⟨(3640,3648),28⟩,⟨(3640,3653),13⟩,⟨(3643,3664),12⟩,⟨(3652,3660),11⟩,⟨(3652,3665),17⟩,⟨(3907,3932),12⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3912,3932),32⟩,⟨(3919,3944),6⟩,⟨(3920,3929),31⟩,⟨(3920,3934),12⟩,⟨(3924,3944),14⟩,⟨(3932,3941),17⟩,⟨(3932,3946),16⟩,⟨(4188,4212),13⟩,⟨(4193,4212),27⟩,⟨(4200,4210),20⟩,⟨(4200,4215),4⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4200,4224),18⟩,⟨(4205,4224),26⟩,⟨(4212,4222),20⟩,⟨(4212,4227),12⟩,⟨(4469,4492),13⟩,⟨(4474,4492),25⟩,⟨(4480,4491),26⟩,⟨(4480,4496),9⟩,⟨(4481,4504),15⟩,⟨(4486,4504),20⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4492,4503),19⟩,⟨(4492,4508),16⟩,⟨(4750,4772),12⟩,⟨(4755,4772),17⟩,⟨(4760,4772),21⟩,⟨(4760,4777),4⟩,⟨(4762,4784),16⟩,⟨(4767,4784),24⟩,⟨(4772,4784),27⟩,⟨(4772,4789),10⟩,⟨(5031,5052),11⟩,⟨(5036,5052),6⟩,⟨(5040,5053),6⟩,⟨(5040,5058),1⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5043,5064),17⟩,⟨(5048,5064),13⟩,⟨(5052,5065),10⟩,⟨(5052,5070),11⟩,⟨(5312,5332),7⟩,⟨(5317,5332),2⟩,⟨(5320,5334),1⟩,⟨(5320,5339),3⟩,⟨(5324,5344),13⟩,⟨(5329,5344),5⟩,⟨(5332,5346),6⟩,⟨(5332,5351),5⟩,⟨(5593,5612),3⟩,⟨(5598,5612),1⟩,⟨(5600,5615),1⟩,⟨(5605,5624),5⟩,⟨(5610,5624),1⟩,⟨(5612,5627),1⟩,⟨(5612,5632),3⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 3026 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3026 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2982
