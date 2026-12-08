module
public import DistinctCycleLengths.V2K14FixedEvents

/-! A trace for one affine fixed row. An interval has integer endpoint
numerators a,b over a common edge denominator. Its exact multiplicity
is converted into units using the common multiple of all widths; the
total is rounded only after summing the simultaneously active groups. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine

structure Band where
  a : Nat
  b : Nat
  copies : Nat
  units : Nat
  lo : Nat
  hi : Nat
  enter : Nat
  leave : Nat
  deriving Inhabited

structure Cut where
  location : Nat
  units : Nat
  source : Nat
  refs : List Nat
  deriving Inhabited

structure Trace where
  id : Nat
  massNum : Nat
  massDen : Nat
  edgeDen : Nat
  multiple : Nat
  bands : Nat
  cuts : Nat
  band : Nat → Band
  cut : Nat → Cut

def Trace.jumps (a : Trace) : Sweep where
  count := a.bands
  knots := a.cuts
  source i := let p := a.band i; ⟨a.id,p.lo,p.hi,p.enter,p.leave,((p.units:Int),0,0)⟩
  knot k := let p := a.cut k; ⟨p.location,1,p.refs,((p.units:Int),0,0)⟩

def Trace.bandOK (a : Trace) (raw : Sweep) (i : Nat) : Bool :=
  let p := a.band i
  let l := raw.knot (a.cut p.lo).location
  let h := raw.knot (a.cut p.hi).location
  decide (p.a<p.b ∧ p.lo<p.hi ∧ p.hi<a.cuts ∧
    p.units*(p.b-p.a)=p.copies*a.multiple ∧
    p.a*l.denominator = l.numerator*a.edgeDen ∧ p.b*h.denominator = h.numerator*a.edgeDen)

def Trace.cutOK (a : Trace) (raw : Sweep) (i : Nat) : Bool :=
  let x := a.cut i
  let y := a.cut (i+1)
  let p := raw.source x.source
  decide (x.location<raw.knots ∧ (i+1<a.cuts →
    (x.location<y.location ∧ (x.units=0 ∨
    (x.source<raw.count ∧ p.row=a.id ∧ p.lo≤x.location ∧ y.location≤p.hi ∧
      p.coeff.2=(0,0) ∧ (a.massNum*a.edgeDen*x.units*10^22 : Nat) ≤
        p.coeff.1 * (a.massDen*a.multiple:Nat))))))

structure Trace.Valid (a : Trace) (raw : Sweep) : Prop where
  id_lt : a.id<969
  edge_pos : 0<a.edgeDen
  mass_pos : 0<a.massDen
  multiple_pos : 0<a.multiple
  jumps : a.jumps.Valid
  bands : ∀ i<a.bands,a.bandOK raw i
  cuts : ∀ j<a.cuts,a.cutOK raw j

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
