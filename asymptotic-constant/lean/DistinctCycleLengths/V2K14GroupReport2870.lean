module
public import DistinctCycleLengths.V2K14GroupEvidence2870
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2870
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1768,1772),10⟩,⟨(1790,1795),10⟩,⟨(2328,2332),15⟩,⟨(2350,2355),20⟩,⟨(2910,2915),2⟩,⟨(2932,2938),40⟩,⟨(2954,2961),50⟩,⟨(2976,2984),10⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3514,3521),100⟩,⟨(3536,3544),80⟩,⟨(3558,3567),10⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3580,3590),25⟩,⟨(4074,4081),10⟩,⟨(4096,4104),70⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4118,4127),110⟩,⟨(4140,4150),90⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4162,4173),50⟩,⟨(4184,4196),10⟩,⟨(4678,4687),110⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4700,4710),180⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4722,4733),80⟩,⟨(4744,4756),35⟩,⟨(4766,4779),20⟩,⟨(4810,4825),10⟩,⟨(5238,5247),10⟩,⟨(5260,5270),20⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(5282,5293),60⟩,⟨(5304,5316),60⟩,⟨(5326,5339),70⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(5348,5362),20⟩,⟨(5370,5385),10⟩,⟨(5392,5408),10⟩,⟨(5820,5830),1⟩,⟨(5842,5853),10⟩,⟨(5864,5876),20⟩,⟨(5886,5899),10⟩,⟨(5930,5945),2⟩,⟨(6040,6060),1⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8]
theorem source_report : report = MovingHistogram.lookup 2914 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2914 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2870
