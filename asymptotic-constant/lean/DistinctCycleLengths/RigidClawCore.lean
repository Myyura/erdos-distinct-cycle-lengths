module
public import DistinctCycleLengths.RigidClawDrawing

/-! Adding a vertex adjacent to three distinct old vertices preserves
simplicity and 3-connectivity and increases the excess by two. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel.Claw
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {M : LinkModel F} (C : M.Claw)

theorem noloop (i) : (C.graph i).1≠(C.graph i).2 := by
  rcases i with a|j
  · exact fun h => M.noloop a (Option.some.inj h)
  · exact Ne.symm (Option.some_ne_none _)

theorem simple (old : M.Simple) : Function.Injective (fun i => s((C.graph i).1,(C.graph i).2)) := by
  rintro (i|i) (j|j) eq
  · apply congrArg Sum.inl;apply old;apply Sym2.map.injective (f := some) (Option.some_injective _);exact eq
  · obtain ⟨bad,_⟩|⟨_,bad⟩ := Sym2.eq_iff.mp eq <;> exact (Option.some_ne_none _ bad).elim
  · obtain ⟨bad,_⟩|⟨bad,_⟩ := Sym2.eq_iff.mp eq <;> exact (Option.some_ne_none _ bad.symm).elim
  · obtain ⟨_,equal⟩|⟨bad,_⟩ := Sym2.eq_iff.mp eq
    · exact congrArg Sum.inr (C.tip.injective (Option.some.inj equal))
    · exact (Option.some_ne_none _ bad.symm).elim

theorem rigid : VertexConnectivity (underlying C.graph) 3 := by
  let K := underlying C.graph
  have old {a b : M.verts} (adj : (underlying M.graph).Adj a b) : K.Adj (some a) (some b) := by
    obtain ⟨ne,i,c⟩ := adj
    refine ⟨(Option.some_injective _).ne ne,.inl i,?_⟩
    rcases c with eq|eq
    · exact Or.inl (congrArg (TwoTrees.onEnds some) eq)
    · exact Or.inr (congrArg (TwoTrees.onEnds some) eq)
  have leg (i : Fin 3) : K.Adj none (some (C.tip i)) := ⟨Ne.symm (Option.some_ne_none _),.inr i,Or.inl rfl⟩
  refine ⟨by rw [Fintype.card_option];have := M.rigid.1;omega,?_⟩
  intro r small col agree
  let R := univ.filter (fun v : M.verts => some v∈r)
  have rsmall : R.card<3 := by
    have sub : R.image some ⊆ r := by rintro _ hz;obtain ⟨v,h,rfl⟩ := mem_image.mp hz;exact (mem_filter.mp h).2
    have cap := card_le_card sub;rw [card_image_of_injective _ (Option.some_injective _)] at cap;omega
  have oldSurv (a : M.verts) : some a∉r ↔ a∉R := by simp [R]
  have aligned (a : M.verts) (ha : some a∉r) (b : M.verts) (hb : some b∉r) : col (some a)=col (some b) := by
    apply M.rigid.2 R rsmall (fun v => col (some v)) _ a ((oldSurv _).mp ha) b ((oldSurv _).mp hb)
    intro x hx y hy ed;exact agree _ ((oldSurv _).mpr hx) _ ((oldSurv _).mpr hy) (old ed)
  have spare : ∃ i : Fin 3,some (C.tip i)∉r := by
    by_contra! blocked
    have sub : (univ.image (fun i : Fin 3 => some (C.tip i))) ⊆ r := by
      rintro _ h;obtain ⟨i,_,rfl⟩ := mem_image.mp h;exact blocked i
    have cap := card_le_card sub
    have inj : Function.Injective (fun i : Fin 3 => some (C.tip i)) := (Option.some_injective _).comp C.tip.injective
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at cap
    omega
  obtain ⟨i,safe⟩ := spare
  have endpt (v : M.verts) (hv : some v∉r) (root : none∉r) : col none=col (some v) :=
    (agree _ root _ safe (leg i)).trans (aligned _ safe _ hv)
  rintro (_|a) ha (_|b) hb
  · rfl
  · exact endpt _ hb ha
  · exact (endpt _ ha hb).symm
  · exact aligned a ha b hb

def model : LinkModel F where
  verts := Option M.verts
  links := M.links ⊕ Fin 3
  graph := C.graph
  noloop := C.noloop
  rigid := C.rigid
  inner := C.size
  vertex := C.vertex
  edge := C.edge
  incidence := C.drawing.incidence

theorem excess : C.model.excess=M.excess+2 := by
  change (Fintype.card (M.links ⊕ Fin 3):ℤ)-Fintype.card (Option M.verts)=_
  simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,LinkModel.excess,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  omega

end DistinctCycleLengths.RigidApex.LinkModel.Claw
