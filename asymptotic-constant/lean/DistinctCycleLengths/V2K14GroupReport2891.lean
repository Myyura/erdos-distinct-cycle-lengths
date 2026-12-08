module
public import DistinctCycleLengths.V2K14GroupEvidence2891
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2891
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1595,1620),2⟩,⟨(1770,1780),5⟩,⟨(1772,1778),5⟩,⟨(2089,2104),10⟩,⟨(2096,2097),10⟩,⟨(2256,2272),15⟩,⟨(2580,2591),10⟩,⟨(2727,2752),5⟩,⟨(2735,2744),5⟩,⟨(2896,2918),5⟩,⟨(2902,2912),5⟩,⟨(2904,2910),30⟩,⟨(3046,3076),5⟩,⟨(3054,3068),5⟩,⟨(3190,3240),1⟩,⟨(3220,3237),5⟩,⟨(3221,3236),5⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3228,3229),90⟩,⟨(3540,3560),5⟩,⟨(3544,3556),5⟩,⟨(3548,3552),70⟩,⟨(3684,3724),10⟩,⟨(3692,3716),10⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3704,3731),25⟩,⟨(3712,3723),25⟩,⟨(3867,3876),50⟩,⟨(4003,4048),5⟩,⟨(4011,4040),5⟩,⟨(4028,4050),35⟩,⟨(4036,4042),35⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4186,4200),100⟩,⟨(4352,4369),70⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4360,4361),70⟩,⟨(4505,4524),90⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4676,4688),85⟩,⟨(4680,4684),85⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4824,4848),55⟩,⟨(4836,4863),50⟩,⟨(4999,5008),30⟩,⟨(5000,5007),30⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(5143,5172),60⟩,⟨(5160,5182),25⟩,⟨(5318,5332),25⟩,⟨(5324,5326),25⟩,⟨(5462,5496),20⟩,⟨(5484,5501),40⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(5637,5656),20⟩,⟨(5645,5648),20⟩,⟨(5808,5820),20⟩,⟨(6100,6144),10⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8]
theorem source_report : report = MovingHistogram.lookup 2935 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2935 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2891
