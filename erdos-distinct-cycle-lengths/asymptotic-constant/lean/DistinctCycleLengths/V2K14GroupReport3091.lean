module
public import DistinctCycleLengths.V2K14GroupEvidence3091
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3091
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1011,1014),2⟩,⟨(1110,1116),1⟩,⟨(1448,1453),2⟩,⟨(1782,1788),6⟩,⟨(1786,1790),1⟩,⟨(1806,1812),10⟩,⟨(1830,1836),4⟩,⟨(2358,2365),2⟩,⟨(2382,2389),8⟩,⟨(2392,2400),5⟩,⟨(2406,2413),6⟩,⟨(2416,2424),8⟩,⟨(2696,2702),4⟩,⟨(2720,2726),16⟩,⟨(2744,2750),12⟩,⟨(2954,2964),6⟩,⟨(2968,2977),4⟩,⟨(2978,2988),5⟩,⟨(2992,3001),12⟩,⟨(3002,3012),16⟩,⟨(3026,3036),15⟩,⟨(3034,3039),2⟩,⟨(3050,3060),2⟩,⟨(3058,3063),8⟩,⟨(3082,3087),6⟩,⟨(3306,3314),8⟩,⟨(3330,3338),24⟩,⟨(3530,3541),2⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3554,3565),4⟩,⟨(3564,3576),5⟩,⟨(3578,3589),24⟩,⟨(3588,3600),4⟩,⟨(3602,3613),40⟩,⟨(3612,3624),9⟩,⟨(3626,3637),10⟩,⟨(3636,3648),6⟩,⟨(3644,3651),4⟩,⟨(3668,3675),12⟩,⟨(3868,3878),4⟩,⟨(3892,3902),8⟩,⟨(3916,3926),48⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3940,3950),80⟩,⟨(3964,3974),20⟩,⟨(4102,4116),1⟩,⟨(4140,4153),4⟩,⟨(4164,4177),6⟩,⟨(4174,4188),4⟩,⟨(4188,4201),24⟩,⟨(4206,4215),2⟩,⟨(4212,4225),30⟩,⟨(4222,4236),2⟩,⟨(4230,4239),4⟩,⟨(4246,4260),1⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(4254,4263),24⟩,⟨(4278,4287),40⟩,⟨(4302,4311),10⟩,⟨(4478,4490),8⟩,⟨(4502,4514),12⟩,⟨(4526,4538),48⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4550,4562),60⟩,⟨(4750,4765),6⟩,⟨(4798,4813),10⟩,⟨(4816,4827),4⟩,⟨(4822,4837),12⟩,⟨(4840,4851),6⟩,⟨(4846,4861),4⟩,⟨(4864,4875),24⟩,⟨(4888,4899),30⟩,⟨(5088,5102),12⟩,⟨(5136,5150),20⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5160,5174),24⟩,⟨(5184,5198),8⟩,⟨(5426,5439),6⟩,⟨(5474,5487),10⟩,⟨(5498,5511),12⟩,⟨(5522,5535),4⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 3135 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3135 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3091
