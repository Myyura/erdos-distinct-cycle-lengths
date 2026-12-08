module
public import DistinctCycleLengths.V2HullShard00
public import DistinctCycleLengths.V2HullShard01
public import DistinctCycleLengths.V2HullShard02
public import DistinctCycleLengths.V2HullShard03
public import DistinctCycleLengths.V2HullShard04
public import DistinctCycleLengths.V2HullShard05
public import DistinctCycleLengths.V2HullShard06
public import DistinctCycleLengths.V2HullShard07
public import DistinctCycleLengths.V2HullShard08
public import DistinctCycleLengths.V2HullShard09
public import DistinctCycleLengths.V2HullShard10
public import DistinctCycleLengths.V2HullShard11
public import DistinctCycleLengths.V2HullShard12
public import DistinctCycleLengths.V2HullShard13
public import DistinctCycleLengths.V2HullShard14
public import DistinctCycleLengths.V2HullShard15
public import DistinctCycleLengths.V2HullShard16
public import DistinctCycleLengths.V2HullShard17
public import DistinctCycleLengths.V2HullShard18
public import DistinctCycleLengths.V2HullShard19
public import DistinctCycleLengths.V2HullShard20
public import DistinctCycleLengths.V2HullShard21
public import DistinctCycleLengths.V2HullShard22
public import DistinctCycleLengths.V2HullShard23
public import DistinctCycleLengths.V2HullShard24
public import DistinctCycleLengths.V2HullShard25

@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
def batches : List (List Entry) := [batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,batch11,batch12,batch13,batch14,batch15,batch16,batch17,batch18,batch19,batch20,batch21,batch22,batch23,batch24,batch25]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem exhaustive : batches.flatten.map Prod.fst = catalogue := by decide +kernel
theorem all_valid : batches.flatten.all valid = true := by
  simp [batches,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22,check23,check24,check25]

end DistinctCycleLengths.V2.TwoState.Hull
