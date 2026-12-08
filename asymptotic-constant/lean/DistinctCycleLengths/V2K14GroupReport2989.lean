module
public import DistinctCycleLengths.V2K14GroupEvidence2989
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2989
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1415,1420),9⟩,⟨(1475,1480),2⟩,⟨(1585,1592),1⟩,⟨(2264,2272),18⟩,⟨(2324,2332),8⟩,⟨(2434,2444),4⟩,⟨(2547,2556),11⟩,⟨(2607,2616),6⟩,⟨(2717,2728),3⟩,⟨(2830,2840),18⟩,⟨(2890,2900),12⟩,⟨(3000,3012),6⟩,⟨(3113,3124),54⟩,⟨(3173,3184),44⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3283,3296),22⟩,⟨(3396,3408),40⟩,⟨(3456,3468),40⟩,⟨(3566,3580),20⟩,⟨(3679,3692),21⟩,⟨(3739,3752),26⟩,⟨(3849,3864),13⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3962,3976),54⟩,⟨(4022,4036),84⟩,⟨(4132,4148),42⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4245,4260),45⟩,⟨(4305,4320),90⟩,⟨(4415,4432),45⟩,⟨(4528,4544),18⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4588,4604),48⟩,⟨(4698,4716),24⟩,⟨(4811,4828),27⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4871,4888),102⟩,⟨(4981,5000),51⟩,⟨(5094,5112),13⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(5154,5172),78⟩,⟨(5264,5284),39⟩,⟨(5720,5740),20⟩,⟨(5830,5852),10⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6]
theorem source_report : report = MovingHistogram.lookup 3033 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3033 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2989
