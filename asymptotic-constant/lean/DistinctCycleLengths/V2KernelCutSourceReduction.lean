module
public import DistinctCycleLengths.V2KernelThreeCutSource
public import DistinctCycleLengths.V2ThreeCutKernelReduction

/-! Physical sources on the two capped shores of a proper three-edge
cut give a source on the original simple graph. The exact reserve
balance is independent of the choice and ordering of the three ports. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph Mesh Mesh.EarCount Mesh.Subdivision RigidApex TwoTrees ThreeCut
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E V F U : Type} {g : E → V × V} {h : F → U × U}

attribute [local instance 3000] Classical.propDecidable in
theorem source_relabelling [DecidableEq E] [DecidableEq F]
    (L : Relabelling g h) (P : Payment g) (src : SourceConditions P) :
    SourceConditions (L.payment P) := by
  constructor
  · intro s f
    obtain ⟨e,rfl⟩ := L.edge.surjective f
    simpa [Payment.load,Relabelling.payment] using src.unit s e
  · exact src.bounds
  · intro s χ add nz
    let push (S : Finset E) := S.map L.edge.toEmbedding
    let ψ := χ ∘ push
    have linear : Character g ψ := by
      intro S T es et
      have eq : push (S ∆ T)=push S ∆ push T := by
        ext e; simp only [push,mem_symmDiff,mem_map_equiv]
      simpa only [ψ,Function.comp_apply,eq] using add _ _ ((L.even S).mpr es) ((L.even T).mpr et)
    obtain ⟨T,even,odd⟩ := nz
    let S := T.map L.edge.symm.toEmbedding
    have eq : push S=T := by ext e; simp [push,S]
    have nonzero : NontrivialCharacter g ψ :=
      ⟨S,(L.even S).mp (by change Circulation h (push S); rwa [eq]),by simpa [ψ,eq] using odd⟩
    exact src.odd s ψ linear nonzero

theorem reserve_relabelling [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    (L : Relabelling g h) (P : Payment g) (s : Fin 2) :
    sourceReserve (L.payment P) s=sourceReserve P s := by
  simp only [sourceReserve,sourceScore,Relabelling.payment,←Fintype.card_congr L.edge,
    ←Fintype.card_congr L.vert]

/-- A witness certifying a specified reserve on the given physical graph. -/
def HasReserve [DecidableEq E] [Fintype E] [Fintype V] (g : E → V × V) (b : ℝ) : Prop :=
  ∃ P : Payment g,SourceConditions P ∧ ∀ s,b ≤ sourceReserve P s

theorem reserve_transport [DecidableEq E] [DecidableEq F] [Fintype E] [Fintype F]
    [Fintype V] [Fintype U] (L : Relabelling g h) {b : ℝ} :
    HasReserve g b → HasReserve h b := by
  rintro ⟨P,src,score⟩
  exact ⟨L.payment P,source_relabelling L P src,fun s => (score s).trans_eq (reserve_relabelling L P s).symm⟩

attribute [local instance 3000] Classical.propDecidable in
theorem two_sum_hasReserve [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (D : PhysicalSplit g) {a b : ℝ} (left : HasReserve D.leftEnds a)
    (right : HasReserve D.rightEnds b) : HasReserve g (a+b) := by
  obtain ⟨L,ls,lb⟩ := left
  obtain ⟨R,rs,rb⟩ := right
  exact ⟨TwoSum.assemble D L R,physical_two_sum_source D L R ls rs,fun s =>
    (add_le_add (lb s) (rb s)).trans_eq (physical_two_sum_reserve D L R ls.unit rs.unit s).symm⟩

theorem three_cut_hasReserve [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    [DecidableEq E] [DecidableEq F] {u : Fin 3 → V} {v : Fin 3 → U} {a b : ℝ}
    (left : HasReserve (cap g u) a) (right : HasReserve (cap h v) b) :
    HasReserve (joined g h u v) (a+b) := by
  obtain ⟨L,ls,lb⟩ := left
  obtain ⟨R,rs,rb⟩ := right
  exact ⟨ThreeCut.assemble L R,physical_three_cut_source L R ls rs,fun s =>
    (add_le_add (lb s) (rb s)).trans_eq (physical_three_cut_reserve L R ls.unit rs.unit s).symm⟩

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W)

theorem simple_cut_hasReserve (rigid : VertexConnectivity G 3) (inside : 2≤S.card)
    (outside : 2≤Sᶜ.card) (three : (crossEdges G S Sᶜ).card=3) {a b : ℝ}
    (left : HasReserve (ends (capped G S)) a) (right : HasReserve (ends (capped G Sᶜ)) b) :
    HasReserve (ends G) (a+b) := by
  obtain ⟨_,_,⟨l⟩,⟨r⟩,⟨iso⟩⟩ := cut_presentations G S rigid inside outside three
  exact reserve_transport iso (three_cut_hasReserve (reserve_transport l.symm left) (reserve_transport r.symm right))

/-- The reserve needed for the Appendix C strong inequality at the actual Euler rank. -/
def strongCredit [Fintype E] [Fintype V] (_g : E → V × V) : ℝ :=
  let r := (Fintype.card E:ℝ)-Fintype.card V+1
  (3398/1557)*r-scoreBaseline r

theorem credit_relabelling [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    (L : Relabelling g h) : strongCredit g=strongCredit h := by
  simp only [strongCredit,←Fintype.card_congr L.edge,←Fintype.card_congr L.vert]

theorem credit_three_cut [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    (u : Fin 3 → V) (v : Fin 3 → U) :
    strongCredit (joined g h u v) ≤ strongCredit (cap g u)+strongCredit (cap h v) := by
  simp only [strongCredit,scoreBaseline,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one]
  push_cast
  linarith

theorem simple_cut_strong (rigid : VertexConnectivity G 3) (inside : 2≤S.card)
    (outside : 2≤Sᶜ.card) (three : (crossEdges G S Sᶜ).card=3)
    (left : HasReserve (ends (capped G S)) (strongCredit (ends (capped G S))))
    (right : HasReserve (ends (capped G Sᶜ)) (strongCredit (ends (capped G Sᶜ)))) :
    HasReserve (ends G) (strongCredit (ends G)) := by
  obtain ⟨u,v,⟨l⟩,⟨r⟩,⟨iso⟩⟩ := cut_presentations G S rigid inside outside three
  have bound := credit_three_cut (g:=ends (sideGraph G S)) (h:=ends (sideGraph G Sᶜ)) u v
  rw [credit_relabelling l,credit_relabelling r,credit_relabelling iso] at bound
  obtain ⟨P,src,pay⟩ := simple_cut_hasReserve G S rigid inside outside three left right
  exact ⟨P,src,fun s => bound.trans (pay s)⟩

/-- A numbered leaf is represented by an actual three-connected simple
graph with no proper three-edge cut. -/
def IrreducibleLeaf (d : KernelDiagram) : Prop :=
  ∃ (X : Type) (fin : Fintype X) (dec : DecidableEq X) (H : SimpleGraph X) (adj : DecidableRel H.Adj),
    letI := fin
    letI := dec
    letI := adj
    VertexConnectivity H 3 ∧ NoThreeCut H ∧ d.represents (ends H)

def excessRank [Fintype E] [Fintype V] (_g : E → V × V) : ℤ :=
  (Fintype.card E:ℤ)-Fintype.card V-1

theorem excess_relabelling [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    (L : Relabelling g h) : excessRank g=excessRank h := by
  simp only [excessRank,←Fintype.card_congr L.edge,←Fintype.card_congr L.vert]

theorem simple_cut_excess (rigid : VertexConnectivity G 3) (inside : 2≤S.card)
    (outside : 2≤Sᶜ.card) (three : (crossEdges G S Sᶜ).card=3) :
    excessRank (ends (capped G S))+excessRank (ends (capped G Sᶜ))=excessRank (ends G) := by
  obtain ⟨u,v,⟨l⟩,⟨r⟩,⟨iso⟩⟩ := cut_presentations G S rigid inside outside three
  rw [←excess_relabelling l,←excess_relabelling r,←excess_relabelling iso]
  simp only [excessRank,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

/-- Leaf reserves may differ, including deficits for exceptional wheels. -/
def HasSourceLeaves [DecidableEq E] [Fintype E] [Fintype V] (g : E → V × V) : Prop :=
  ∃ leaves : List KernelDiagram, leaves≠[] ∧ (∀ d∈leaves,IrreducibleLeaf d) ∧
    (leaves.map (fun d => excessRank d.graph)).sum=excessRank g ∧
    ∀ b : KernelDiagram → ℝ, (∀ d∈leaves,HasReserve d.graph (b d)) →
      HasReserve g ((leaves.map b).sum)

/-- A finite decomposition of an actual rigid graph, with conserved
excess rank and additive, individually specified leaf reserves. -/
theorem source_leaf_decomposition (rigid : VertexConnectivity G 3) : HasSourceLeaves (ends G) := by
  suffices all : ∀ n : ℕ, ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X)
      [DecidableRel H.Adj], Fintype.card X=n → VertexConnectivity H 3 → HasSourceLeaves (ends H) by
    exact all _ G rfl rigid
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ H _ count conn
    by_cases no : NoThreeCut H
    · let d := numberedKernel (ends H)
      obtain ⟨iso⟩ := numbered_represents (ends H)
      refine ⟨[d],by simp,?_,?_,?_⟩
      · intro l hl
        obtain rfl := List.mem_singleton.mp hl
        exact ⟨X,inferInstance,inferInstance,H,inferInstance,conn,no,⟨iso⟩⟩
      · simpa only [List.map_singleton,List.sum_singleton] using excess_relabelling iso
      · intro b hyp
        simpa only [List.map_singleton,List.sum_singleton] using reserve_transport iso (hyp d (by simp))
    · unfold NoThreeCut at no
      push Not at no
      obtain ⟨T,inside,outside,three⟩ := no
      have reverse : (crossEdges H Tᶜ Tᶜᶜ).card=3 := by simpa using (cross_card H T).trans three
      obtain ⟨L,ln,li,lr,lp⟩ := ih _ (count ▸ capped_smaller T outside) _ rfl
        (capped_rigid H T conn inside outside three.le)
      obtain ⟨R,_,ri,rr,rp⟩ := ih _ (count ▸ capped_smaller Tᶜ (by simpa using inside)) _ rfl
        (capped_rigid H Tᶜ conn outside (by simpa using inside) reverse.le)
      refine ⟨L++R,by simp [ln],?_,?_,?_⟩
      · exact fun d h => (List.mem_append.mp h).elim (li d) (ri d)
      · rw [List.map_append,List.sum_append,lr,rr]
        exact simple_cut_excess H T conn inside outside three
      · intro b hyp
        rw [List.map_append,List.sum_append]
        exact simple_cut_hasReserve H T conn inside outside three
          (lp b (fun d h => hyp d (List.mem_append_left _ h)))
          (rp b (fun d h => hyp d (List.mem_append_right _ h)))

/-- Numbered diagrams use all physical cycles. Payment rows omitted by
an assembly are filled with weight zero, preserving every sum. -/
theorem numbered_reserve_iff (d : KernelDiagram) (b : ℝ) :
    HasReserve d.graph b ↔
      ∃ w : ↥(cycles d.graph) → ℝ, (∀ c,0≤w c ∧ w c≤1/2) ∧
        (∀ e,(∑ c,if e∈c.val then w c else 0)=1) ∧ fullCharacterLoad d w ∧
        scoreBaseline ((d.m:ℝ)-d.n+1)+b ≤ ∑ c,entropyValue (w c) := by
  constructor
  · rintro ⟨P,src,pay⟩
    let emb : P.I ↪ ↥(cycles d.graph) :=
      ⟨fun i => ⟨P.edges i,(mem_cycles_iff ..).mpr ((abstract_circuit_iff ..).mp (P.valid i))⟩,
        fun _ _ eq => P.unique (congrArg Subtype.val eq)⟩
    let w (c : ↥(cycles d.graph)) := if h : ∃ i,emb i=c then (P.label h.choose 0).weight else 0
    have atEmb i : w (emb i)=(P.label i 0).weight := by
      have has : ∃ j,emb j=emb i := ⟨i,rfl⟩
      simp only [w,dite_eq_left has,emb.injective has.choose_spec]
    have transfer (F : Finset (Fin d.m) → ℝ → ℝ) (zero : ∀ S,F S 0=0) :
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
      · exact src.bounds _ _
      · norm_num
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
      simp only [sourceReserve,sourceScore,Fintype.card_fin] at bound
      linarith only [bound]
  · rintro ⟨w,bounded,unit,odd,score⟩
    let P : Payment d.graph := {
      I := ↥(cycles d.graph), finite := inferInstance, edges := Subtype.val,
      valid := fun i => (abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp i.property),
      unique := Subtype.val_injective, label := fun i _ => ⟨w i,kernelHeight (w i)⟩ }
    refine ⟨P,⟨?_,fun i _ => bounded i,?_⟩,fun s => ?_⟩
    · intro s e
      apply Eq.trans _ (unit e)
      apply sum_congr rfl
      intro i _
      by_cases hi : e∈i.val <;> simp [P,hi]
    · intro s χ add nz
      apply (odd χ add nz).trans_eq
      exact sum_congr rfl (fun c _ => by by_cases hi : χ c.val=0 <;> simp [P,hi])
    · simp only [sourceReserve,sourceScore,P,Fintype.card_fin]
      linarith only [score]

/-- A strong source proved by structural gluing meets the off-catalogue
weight conclusion used by the primary C8 upper-bound reduction. -/
theorem entropy_of_strong_reserve (d : KernelDiagram)
    (src : HasReserve d.graph (strongCredit d.graph)) : d.hasEntropyWeights := by
  obtain ⟨w,bounded,unit,_,score⟩ := (numbered_reserve_iff d _).mp src
  refine ⟨w,bounded,unit,?_⟩
  simpa only [strongCredit,Fintype.card_fin,add_sub_cancel] using score

end
end DistinctCycleLengths.V2.TwoState.Hull
