module
public import DistinctCycleLengths.V2KernelDenseSimple
public import DistinctCycleLengths.V2KernelBlockReserve

/-! Dense deletion averaging retains the full character inequalities.
Child sources and their supports are on the actual deleted graphs. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.EarCount SimpleGraph RigidApex Deletion
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E V : Type} [DecidableEq E] [Fintype E] [Fintype V] {g : E → V × V}

/-- All circuits outside the row support have zero weight. The transport
preserves unit loads, odd character loads, and the entropy score. -/
private theorem source_support (P : Payment g) (src : OddSource P) (pay : ∀ s,strongCredit g≤sourceReserve P s) :
    ∃ w : CircuitIndex g → ℝ,(∀ c,(∃ i,w c=(P.label i 0).weight) ∨ w c=0) ∧
      (∀ e,(∑ c,if e∈c.val then w c else 0)=1) ∧
      (∀ χ : Finset E → ZMod 2,Character g χ → NontrivialCharacter g χ →
        1≤∑ c,if χ c.val≠0 then w c else 0) ∧
      (3398/1557:ℝ)*((Fintype.card E:ℝ)-Fintype.card V+1)≤∑ c,entropyValue (w c) := by
  let emb : P.I ↪ CircuitIndex g := ⟨fun i => ⟨P.edges i,P.valid i⟩,fun _ _ eq => P.unique (congrArg Subtype.val eq)⟩
  let w (c : CircuitIndex g) := if h : ∃ i,emb i=c then (P.label h.choose 0).weight else 0
  have atEmb i : w (emb i)=(P.label i 0).weight := by
    have has : ∃ j,emb j=emb i := ⟨i,rfl⟩
    simp only [w,dite_eq_left has,emb.injective has.choose_spec]
  have transfer (F : Finset E → ℝ → ℝ) (zero : ∀ S,F S 0=0) :
      (∑ c,F c.val (w c))=∑ i,F (P.edges i) (P.label i 0).weight := by
    calc
      _ = ∑ c ∈ univ.map emb,F c.val (w c) := by
        symm
        apply sum_subset (subset_univ _)
        intro c _ off
        have miss : ¬∃ i,emb i=c := by simpa using off
        simp [w,miss,zero]
      _ = _ := by
        rw [sum_map]
        exact sum_congr rfl (fun i _ => congrArg (F (P.edges i)) (atEmb i))
  refine ⟨w,fun c => ?_,fun e => ?_,fun χ add nz => ?_,?_⟩
  · dsimp only [w]
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr rfl
  · rw [transfer (fun S x => if e∈S then x else 0) (fun _ => by simp)]
    apply Eq.trans _ (src.unit 0 e)
    apply sum_congr rfl
    intro i _
    by_cases hi : e∈P.edges i <;> simp [hi]
  · rw [transfer (fun S x => if χ S≠0 then x else 0) (fun _ => by simp)]
    apply (src.odd 0 χ add nz).trans_eq
    exact sum_congr rfl (fun i _ => by by_cases hi : χ (P.edges i)=0 <;> simp [hi])
  · rw [transfer (fun _ x => entropyValue x) (fun _ => by simp [entropyValue])]
    have bound := pay 0
    simp only [sourceReserve,sourceScore,strongCredit] at bound
    linarith only [bound]

theorem all_circuit_source (src : HasReserve g (strongCredit g)) :
    ∃ w : CircuitIndex g → ℝ,(∀ c,0≤w c ∧ w c≤1/2) ∧
      (∀ e,(∑ c,if e∈c.val then w c else 0)=1) ∧
      (∀ χ : Finset E → ZMod 2,Character g χ → NontrivialCharacter g χ →
        1≤∑ c,if χ c.val≠0 then w c else 0) ∧
      (3398/1557:ℝ)*((Fintype.card E:ℝ)-Fintype.card V+1)≤∑ c,entropyValue (w c) := by
  obtain ⟨P,src,pay⟩ := src
  obtain ⟨w,collection,rest⟩ := source_support P src.toOdd pay
  refine ⟨w,fun c => ?_,rest⟩
  rcases collection c with ⟨i,eq⟩|eq
  · rw [eq];exact src.bounds _ _
  · rw [eq];norm_num

theorem all_circuit_odd (src : HasOddReserve g (strongCredit g)) :
    ∃ w : CircuitIndex g → ℝ,(∀ c,0≤w c) ∧
      (∀ e,(∑ c,if e∈c.val then w c else 0)=1) ∧
      (∀ χ : Finset E → ZMod 2,Character g χ → NontrivialCharacter g χ →
        1≤∑ c,if χ c.val≠0 then w c else 0) ∧
      (3398/1557:ℝ)*((Fintype.card E:ℝ)-Fintype.card V+1)≤∑ c,entropyValue (w c) := by
  obtain ⟨P,src,pay⟩ := src
  obtain ⟨w,collection,rest⟩ := source_support P src pay
  refine ⟨w,fun c => ?_,rest⟩
  rcases collection c with ⟨i,eq⟩|eq
  · rw [eq];exact src.nonneg _ _
  · rw [eq]

theorem dense_strong_weights (d : KernelDiagram) (enough : 2≤d.m) (nv : 1≤d.n)
    (children : ∀ e,HasReserve (erased d.graph e) (strongCredit (erased d.graph e)))
    (girth : ∀ c : Actual d.graph,3≤c.val.card) (dense : 3*((d.n:ℝ)-1)≤d.m) :
    HasReserve d.graph (strongCredit d.graph) := by
  choose v bnd lu odd bd using fun e => all_circuit_source (children e)
  obtain ⟨caps,unit,score⟩ := dense_weights d enough nv v bnd lu (by simpa only [Fintype.card_fin] using bd) girth dense
  apply (numbered_reserve_iff d _).mpr
  refine ⟨_,caps,unit,retained_characters d.graph enough v lu odd,?_⟩
  simpa only [strongCredit,Fintype.card_fin,add_sub_cancel] using score

variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
/-- The deletion children may contain polygon blocks of weight one. On the
rigid parent the full character inequalities restore the cap on these same
averaged weights. -/
theorem simple_dense_from_odd (conn : VertexConnectivity H 3)
    (dense : 3*(Fintype.card W-1)≤Fintype.card H.edgeSet)
    (children : ∀ e : H.edgeSet,HasOddReserve (ends (eraseEdge H e)) (strongCredit (ends (eraseEdge H e)))) :
    HasReserve (ends H) (strongCredit (ends H)) := by
  let d := numberedKernel (ends H)
  obtain ⟨L⟩ := numbered_represents (ends H)
  have order := conn.1
  have nv : 1≤Fintype.card W := by omega
  have enough : 2≤d.m := by change 2≤Fintype.card H.edgeSet;omega
  have bound : 3*((Fintype.card W:ℝ)-1)≤Fintype.card H.edgeSet := by exact_mod_cast dense
  have child (e : Fin d.m) : HasOddReserve (erased d.graph e) (strongCredit (erased d.graph e)) := by
    obtain ⟨iso⟩ := erased_presentation H d L e
    rw [credit_relabelling iso]
    exact odd_reserve_transport iso.symm (children _)
  choose v pos lu odd bd using fun e => all_circuit_odd (child e)
  obtain ⟨nonneg,unit,score⟩ := dense_core_weights d enough nv v pos lu
    (by simpa only [Fintype.card_fin] using bd) (diagram_girth H d L) bound
  have full := retained_characters d.graph enough v lu odd
  have cap := numberedKernel_half_of_characters H conn _ nonneg unit full
  rw [←credit_relabelling L]
  apply reserve_transport L
  apply (numbered_reserve_iff d _).mpr
  exact ⟨_,fun c => ⟨nonneg c,cap c⟩,unit,full,by
    simpa only [d,strongCredit,Fintype.card_fin,add_sub_cancel] using score⟩

theorem simple_dense_strong (conn : VertexConnectivity H 3)
    (dense : 3*(Fintype.card W-1)≤Fintype.card H.edgeSet)
    (children : ∀ e : H.edgeSet,HasReserve (ends (eraseEdge H e)) (strongCredit (ends (eraseEdge H e)))) :
    HasReserve (ends H) (strongCredit (ends H)) :=
  simple_dense_from_odd H conn dense (fun e => (children e).toOdd)

end
end DistinctCycleLengths.V2.TwoState.Hull
