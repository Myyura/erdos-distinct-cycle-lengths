module
public import DistinctCycleLengths.StructureNetworkWeight

/-! Transport of actual network groups, spanning trees, interfaces and
chord weights to arbitrary consecutive finite labels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.Subdivision RigidApex TwoTrees MetricTrees
open scoped Classical
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
variable {B W : I → Type*} [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))
variable {m n : ℕ} (e : Private B ≃ Fin m) (v : (X ⊕ Private W) ≃ Fin n)
def edgeOwner (a : Fin m) := (e.symm a).1

omit [Fintype I] [Fintype X] [DecidableEq I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)] in
theorem labelled_interface (a b : Fin m) (x : Fin n)
    (ha : incident (labelled e v (expand g N)) a x)
    (hb : incident (labelled e v (expand g N)) b x)
    (ne : edgeOwner e a ≠ edgeOwner e b) :
    ∃ y, v (.inl y)=x ∧ incident g (edgeOwner e a) y ∧ incident g (edgeOwner e b) y := by
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective b
  obtain ⟨x,rfl⟩ := v.surjective x
  simp only [incident,labelled_apply,Equiv.apply_eq_iff_eq] at ha hb
  simp only [edgeOwner,Equiv.symm_apply_apply] at ne ⊢
  obtain ⟨y,eq,h,k⟩ := expansion_interface g N i j a b x ha hb ne
  exact ⟨y,congrArg v eq,h,k⟩

omit [Fintype I] in
theorem labelled_weight (T : Finset (Fin m)) (i : I) :
    networkWeight (edgeOwner e) T i =
      (univ.filter (fun b : B i => e ⟨i,b⟩ ∉ T)).card := by
  classical
  let f (b : B i) := e ⟨i,b⟩
  have fi : Function.Injective f := fun a b h => by simpa using e.injective h
  have equiv : ((univ \ T).filter (fun a => edgeOwner e a=i)) =
      (univ.filter (fun b : B i => f b ∉ T)).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨loc,owner⟩ := mem_filter.mp hz
      obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective z
      have ji : j=i := by simpa [edgeOwner] using owner
      subst j
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp loc).2⟩,rfl⟩
    · intro hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,by simp [edgeOwner,f]⟩
  unfold networkWeight
  rw [equiv,card_image_of_injective _ fi]

omit [Fintype I] [Fintype X] [DecidableEq I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)] in
theorem selected_label_connected (T : Finset (Fin m)) (h : spans (labelled e v (expand g N)) T) :
    VertexConnected (expand g N) (fun _ => True) (fun b => e b ∈ T) := by
  obtain ⟨⟨x,_⟩,conn⟩ := h
  refine ⟨⟨v.symm x,trivial⟩,?_⟩
  intro c h x _ y _
  have q := conn (c ∘ v.symm) (fun a ha _ _ => by
    obtain ⟨b,rfl⟩ := e.surjective a
    simpa using h b ha trivial trivial) (v x) trivial (v y) trivial
  simpa using q

omit [Fintype I] [Fintype X] in
theorem expanded_weight_cap (T : Finset (Fin m)) (h : spans (labelled e v (expand g N)) T) (i : I) :
    networkWeight (edgeOwner e) T i ≤ (Fintype.card (B i)+1 - Fintype.card (External (W i)))+1 := by
  rw [labelled_weight]
  convert! network_chord_bound g N _ (selected_label_connected g N e v T h) i using 1
  congr!

end DistinctCycleLengths.Structure
