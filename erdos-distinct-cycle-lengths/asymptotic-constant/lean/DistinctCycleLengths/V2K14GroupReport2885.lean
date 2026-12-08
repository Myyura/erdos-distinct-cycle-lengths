module
public import DistinctCycleLengths.V2K14GroupEvidence2885
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2885
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1600,1615),2⟩,⟨(1772,1778),5⟩,⟨(1774,1776),5⟩,⟨(2092,2101),10⟩,⟨(2096,2097),10⟩,⟨(2260,2268),15⟩,⟨(2583,2588),10⟩,⟨(2732,2747),5⟩,⟨(2736,2743),5⟩,⟨(2902,2912),5⟩,⟨(2904,2910),5⟩,⟨(2906,2908),30⟩,⟨(3052,3070),5⟩,⟨(3056,3066),5⟩,⟨(3200,3230),1⟩,⟨(3224,3233),5⟩,⟨(3225,3232),5⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3228,3229),90⟩,⟨(3544,3556),5⟩,⟨(3548,3552),75⟩,⟨(3692,3716),10⟩,⟨(3696,3712),10⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3711,3724),25⟩,⟨(3715,3720),25⟩,⟨(3868,3875),50⟩,⟨(4012,4039),5⟩,⟨(4016,4035),5⟩,⟨(4034,4044),35⟩,⟨(4038,4040),35⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4188,4198),100⟩,⟨(4357,4364),70⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4360,4361),70⟩,⟨(4508,4521),90⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4680,4684),170⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4828,4844),55⟩,⟨(4843,4856),50⟩,⟨(5000,5007),30⟩,⟨(5003,5004),30⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(5148,5167),60⟩,⟨(5166,5176),25⟩,⟨(5320,5330),25⟩,⟨(5324,5326),25⟩,⟨(5468,5490),20⟩,⟨(5489,5496),40⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(5640,5653),20⟩,⟨(5644,5649),20⟩,⟨(5812,5816),20⟩,⟨(6108,6136),10⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8]
theorem source_report : report = MovingHistogram.lookup 2929 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2929 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2885
