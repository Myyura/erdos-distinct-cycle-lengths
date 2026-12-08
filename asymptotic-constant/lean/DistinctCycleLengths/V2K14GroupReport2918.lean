module
public import DistinctCycleLengths.V2K14GroupEvidence2918
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2918
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1152,1156),2⟩,⟨(1410,1415),7⟩,⟨(1458,1463),1⟩,⟨(1716,1722),2⟩,⟨(1998,2005),4⟩,⟨(2256,2264),13⟩,⟨(2280,2288),2⟩,⟨(2304,2312),6⟩,⟨(2538,2547),8⟩,⟨(2562,2571),8⟩,⟨(2586,2595),4⟩,⟨(2820,2830),12⟩,⟨(2844,2854),20⟩,⟨(2868,2878),11⟩,⟨(2892,2902),2⟩,⟨(3102,3113),33⟩,⟨(3126,3137),28⟩,⟨(3150,3161),31⟩,⟨(3174,3185),2⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3384,3396),22⟩,⟨(3408,3420),41⟩,⟨(3432,3444),22⟩,⟨(3456,3468),5⟩,⟨(3666,3679),10⟩,⟨(3690,3703),57⟩,⟨(3714,3727),22⟩,⟨(3738,3751),15⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3948,3962),26⟩,⟨(3972,3986),55⟩,⟨(3996,4010),56⟩,⟨(4020,4034),13⟩,⟨(4230,4245),20⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4254,4269),55⟩,⟨(4278,4293),50⟩,⟨(4302,4317),13⟩,⟨(4512,4528),9⟩,⟨(4536,4552),65⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4560,4576),49⟩,⟨(4584,4600),31⟩,⟨(4794,4811),13⟩,⟨(4818,4835),45⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4842,4859),71⟩,⟨(4866,4883),21⟩,⟨(5076,5094),6⟩,⟨(5100,5118),25⟩,⟨(5124,5142),40⟩,⟨(5148,5166),9⟩,⟨(5382,5401),17⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5406,5425),18⟩,⟨(5430,5449),17⟩,⟨(5688,5708),12⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 2962 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2962 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2918
