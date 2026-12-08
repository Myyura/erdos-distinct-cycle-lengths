module
public import DistinctCycleLengths.V2K14FixSmallCounts000
public import DistinctCycleLengths.V2K14FixedAffine00
public import DistinctCycleLengths.V2K14FixedBandBinding
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14Shape29

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.Small
open V2K14Fixed V2MaskGraph

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def bound0 : Binding := ⟨0,V2K14FixedAffine00.rows0[0],V2K14Moving.Spectra.shape119,bands0⟩
theorem valid0 : bound0.Valid := ⟨by decide +kernel,count0⟩

def bound1 : Binding := ⟨1,V2K14FixedAffine00.rows0[1],V2K14Moving.Spectra.shape119,bands1⟩
theorem valid1 : bound1.Valid := ⟨by decide +kernel,count1⟩

def bound2 : Binding := ⟨2,V2K14FixedAffine00.rows0[2],V2K14Moving.Spectra.shape118,bands2⟩
theorem valid2 : bound2.Valid := ⟨by decide +kernel,count2⟩

def bound3 : Binding := ⟨3,V2K14FixedAffine00.rows0[3],V2K14Moving.Spectra.shape118,bands3⟩
theorem valid3 : bound3.Valid := ⟨by decide +kernel,count3⟩

def bound4 : Binding := ⟨4,V2K14FixedAffine00.rows0[4],V2K14Moving.Spectra.shape118,bands4⟩
theorem valid4 : bound4.Valid := ⟨by decide +kernel,count4⟩

def bound5 : Binding := ⟨5,V2K14FixedAffine00.rows0[5],V2K14Moving.Spectra.shape118,bands5⟩
theorem valid5 : bound5.Valid := ⟨by decide +kernel,count5⟩

def bound6 : Binding := ⟨6,V2K14FixedAffine00.rows0[6],V2K14Moving.Spectra.shape118,bands6⟩
theorem valid6 : bound6.Valid := ⟨by decide +kernel,count6⟩

def bound10 : Binding := ⟨10,V2K14FixedAffine00.rows1[2],V2K14Moving.MidSpectra.shape41,bands10⟩
theorem valid10 : bound10.Valid := ⟨by decide +kernel,count10⟩

def bindings0 := [bound0,bound1,bound2,bound3,bound4,bound5,bound6,bound10]
theorem checked0 : ∀b∈bindings0,b.Valid := by
  unfold bindings0
  apply bind_cons valid0
  apply bind_cons valid1
  apply bind_cons valid2
  apply bind_cons valid3
  apply bind_cons valid4
  apply bind_cons valid5
  apply bind_cons valid6
  apply bind_cons valid10
  exact fun _ h => (List.not_mem_nil h).elim

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.Small
