module
public import DistinctCycleLengths.CutoffPartRank
public import DistinctCycleLengths.CutoffPartLift
public import DistinctCycleLengths.StructureForestRank

/-! Euler rank under contraction of a forest in a finite labelled multigraph.
Isolated vertices and the empty forest are included. Surviving edges retain
their labels, even if some become loops or parallel edges. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.TwoTrees
open Finset Mesh Mesh.Subdivision Mesh.EarCount Mesh.Cutoff Structure
open scoped Classical BigOperators
variable {A V : Type*}

theorem forest_components_card [Fintype A] [Fintype V] (g : A → V × V) (forest : Forest g) :
    Nat.card (Components g) + Fintype.card A = Fintype.card V := by
  let i := Fintype.equivFin A
  let j := Fintype.equivFin V
  let G := labelled i j g
  let P : Part G := ⟨univ,univ,fun _ _ => ⟨mem_univ _,mem_univ _⟩⟩
  let ae : A ≃ ↥P.edges :=
    ⟨fun x => ⟨i x,mem_univ _⟩,fun y => i.symm y.val,i.symm_apply_apply,fun y => Subtype.ext (i.apply_symm_apply _)⟩
  let av : V ≃ ↥P.verts :=
    ⟨fun x => ⟨j x,mem_univ _⟩,fun y => j.symm y.val,j.symm_apply_apply,fun y => Subtype.ext (j.apply_symm_apply _)⟩
  have cc : Nat.card (Components g) = P.cc := Nat.card_congr (components_transport g P.ends ae av (by
    intro x
    apply Prod.ext <;> apply Subtype.ext <;> simp [Part.ends,P,G,ae,av])).some
  have independent : Independent G univ := by
    intro s _ even
    let t := s.map i.symm.toEmbedding
    have eq : t.map i.toEmbedding=s := by ext; simp [t]
    have circ : Circulation g t := (labelled_circulation i j g t).mp (eq ▸ circulation_iff.mpr even)
    have empty := forest t ∅ (fun c => (circ c).trans (by simp [moment]))
    simpa [empty] using eq.symm
  have upper := rank_le_nonforest P independent
  have lower : 0 ≤ P.rank := by
    rw [←(partPieces_spec P).2.2]
    exact sum_nonneg fun _ _ => Int.natCast_nonneg _
  have es : P.edges.card=Fintype.card A := by simp [P]
  have vs : P.verts.card=Fintype.card V := by simp [P]
  have zero : (P.edges \ univ).card=0 := by simp
  rw [zero] at upper
  unfold Part.rank at lower upper
  rw [es,vs,←cc] at lower upper
  omega

/-- Surviving original edge labels, with the ends projected to their forest components. -/
def contractedGraph (G : A → V × V) (Z : Finset A) :
    {e : A // e∉Z} → Components (fun e : ↥Z => G e.val) × Components (fun e : ↥Z => G e.val) :=
  fun e => shrink G Z e.val

/-- Contracting an arbitrary labelled edge set preserves the connected components. -/
def contractedComponentsEquiv (G : A → V × V) (Z : Finset A) :
    Components (contractedGraph G Z) ≃ Components G := by
  let g := fun e : ↥Z => G e.val
  let H := contractedGraph G Z
  let up : Components g → Components G :=
    Quot.lift (cl G) (by rintro _ _ ⟨i,rfl,rfl⟩; exact Quot.sound ⟨i.val,rfl,rfl⟩)
  let down : Components G → Components H :=
    Quot.lift (fun v => cl H (cl g v)) (by
      rintro _ _ ⟨e,rfl,rfl⟩
      by_cases he : e∈Z
      · exact congrArg (cl H) (Quot.sound ⟨⟨e,he⟩,rfl,rfl⟩ : cl g (G e).1=cl g (G e).2)
      · exact Quot.sound ⟨⟨e,he⟩,rfl,rfl⟩)
  let back : Components H → Components G :=
    Quot.lift up (by rintro _ _ ⟨e,rfl,rfl⟩; exact Quot.sound ⟨e.val,rfl,rfl⟩)
  refine ⟨back,down,?_,?_⟩
  · intro q
    induction q using Quot.inductionOn with | h v => induction v using Quot.inductionOn with | h u => rfl
  · intro q; induction q using Quot.inductionOn with | h v => rfl

/-- Equal Euler ranks before and after contracting any forest. -/
theorem contracted_rank [Fintype A] [Fintype V] (G : A → V × V) (Z : Finset A)
    (forest : Forest (fun e : ↥Z => G e.val)) :
    Nat.card {e : A // e∉Z} + Nat.card (Components (contractedGraph G Z)) -
        Nat.card (Components (fun e : ↥Z => G e.val)) =
      Fintype.card A + Nat.card (Components G) - Fintype.card V := by
  have verts := forest_components_card _ forest
  rw [Fintype.card_coe] at verts
  have edges : Nat.card {e : A // e∉Z} + Z.card = Fintype.card A := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun e : A => e∈Z),Fintype.card_coe]
    exact Nat.sub_add_cancel (card_le_univ Z)
  rw [Nat.card_congr (contractedComponentsEquiv G Z)]
  omega

end DistinctCycleLengths.TwoTrees
