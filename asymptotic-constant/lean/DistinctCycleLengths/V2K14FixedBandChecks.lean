module
public import DistinctCycleLengths.V2K14FixedBandTrace

/-! Group the numerical checks for each local trace without constructing a
separate copy of its active-band sum. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine

def Trace.sourceCheck (a : Trace) (s : Sweep) (i : Nat) : Bool :=
  a.jumps.checkSource i && a.bandOK s i

def Trace.locationCheck (a : Trace) (s : Sweep) (j : Nat) : Bool :=
  a.jumps.checkKnot j && a.cutOK s j

theorem Trace.valid_of_checks (a : Trace) (s : Sweep)
    (id : a.id<969) (edge : 0<a.edgeDen) (mass : 0<a.massDen) (mult : 0<a.multiple)
    (sources : ∀i<a.bands,a.sourceCheck s i) (locations : ∀k<a.cuts,a.locationCheck s k) :
    a.Valid s := by
  have parts (i : Nat) (hi : i<a.bands) : a.jumps.checkSource i ∧ a.bandOK s i := by
    simpa only [Trace.sourceCheck,Bool.and_eq_true] using sources i hi
  have knots (k : Nat) (hk : k<a.cuts) : a.jumps.checkKnot k ∧ a.cutOK s k := by
    simpa only [Trace.locationCheck,Bool.and_eq_true] using locations k hk
  exact ⟨id,edge,mass,mult,⟨fun i hi => (parts i hi).1,fun j hj => (knots j hj).1⟩,
    fun i hi => (parts i hi).2,fun j hj => (knots j hj).2⟩

theorem valid_cons {s : Sweep} {a : Trace} {xs : List Trace} (head : a.Valid s)
    (rest : ∀ b∈xs,b.Valid s) : ∀ b∈a::xs,b.Valid s := by
  intro b h
  obtain rfl|mem := List.mem_cons.mp h
  · exact head
  · exact rest _ mem

theorem valid_append {s : Sweep} {xs ys : List Trace}
    (head : ∀ a∈xs,a.Valid s) (tail : ∀ a∈ys,a.Valid s) :
    ∀ a∈xs++ys,a.Valid s := by
  intro a h
  exact (List.mem_append.mp h).elim (head a) (tail a)

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
