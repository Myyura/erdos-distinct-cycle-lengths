module

public import DistinctCycleLengths.Vendor.HypergraphMatching.Indexed
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! A regular cover of a uniform indexed hypergraph. For each original
vertex, missing incidences are filled by distinct slopes in an affine
plane. Each original sheet recovers the given hypergraph. -/
@[expose] public section
namespace DistinctCycleLengths.HypergraphMatching
open HadwigerLean Finset
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V]
variable (H : IndexedHypergraph V E) {r D p : ℕ} [Fact p.Prime]

abbrev Sheet (r p : ℕ) := Fin r × ZMod p
abbrev Line (V : Type*) (D p : ℕ) := V × Fin D × ZMod p
abbrev Copies (V E : Type*) (r D p : ℕ) := (E × Sheet r p) ⊕ Line V D p

def lineSet (a : Line V D p) : Finset (V × Sheet r p) :=
  univ.image (fun j : Fin r => (a.1,j,a.2.2 + (j : ℕ)*(a.2.1.val : ZMod p)))

omit [Fintype V] in
@[simp] theorem mem_lineSet (a : Line V D p) (v : V) (l : Sheet r p) :
    (v,l) ∈ lineSet a ↔ v=a.1 ∧ l.2 = a.2.2 + (l.1 : ℕ)*(a.2.1.val : ZMod p) := by
  rcases l with ⟨j,t⟩
  simp [lineSet,eq_comm]

def lines (H : IndexedHypergraph V E) (D p : ℕ) [Fact p.Prime] : Finset (Line V D p) :=
  univ.filter (fun a => a.1 ∈ H.vertices ∧ a.2.1.val < D - H.degree a.1)

@[simp] theorem mem_lines (a : Line V D p) :
    a ∈ lines H D p ↔ a.1 ∈ H.vertices ∧ a.2.1.val < D-H.degree a.1 := by simp [lines]

def sheetEdge (F : Finset V) (l : Sheet r p) : Finset (V × Sheet r p) := F.product {l}

omit [Fintype V] [DecidableEq V] [Fact p.Prime] in
@[simp] theorem mem_sheetEdge (F : Finset V) (l l' : Sheet r p) (v : V) :
    (v,l') ∈ sheetEdge F l ↔ v ∈ F ∧ l'=l := by simp [sheetEdge,eq_comm]

def regularCover (r D p : ℕ) [Fact p.Prime] : IndexedHypergraph (V × Sheet r p) (Copies V E r D p) where
  vertices := H.vertices ×ˢ univ
  edges := (H.edges ×ˢ univ).disjSum (lines H D p)
  edge := Sum.elim (fun a => sheetEdge (H.edge a.1) a.2) lineSet
  edge_subset := by
    rintro (⟨e,l⟩|a) he ⟨v,l'⟩ hv
    · exact mem_product.mpr ⟨H.edge_subset e (mem_product.mp (inl_mem_disjSum.mp he)).1
        (mem_sheetEdge .. |>.mp hv).1,mem_univ _⟩
    · obtain ⟨eq,-⟩ := (mem_lineSet a v l').mp hv
      exact mem_product.mpr ⟨eq ▸ ((mem_lines H a).mp (inr_mem_disjSum.mp he)).1,mem_univ _⟩

theorem cover_uniform (hu : H.IsUniform r) : (regularCover H r D p).IsUniform r := by
  rintro (⟨e,l⟩|⟨v,j,b⟩) he
  · have eh := (mem_product.mp (inl_mem_disjSum.mp he)).1
    simpa [regularCover,sheetEdge] using hu e eh
  · change (univ.image (fun i : Fin r => (v,i,b+(i:ℕ)*(j.val:ZMod p)))).card = r
    rw [card_image_of_injective _ (fun i j eq => congrArg (fun x => x.2.1) eq)]
    simp

private theorem filter_disj_card {α β : Type*} (s : Finset α) (t : Finset β) (P : α ⊕ β → Prop) [DecidablePred P] :
    ((s.disjSum t).filter P).card = (s.filter (fun x => P (.inl x))).card + (t.filter (fun x => P (.inr x))).card := by
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp

private theorem incident_lines_card (v : V) (hv : v ∈ H.vertices) (l : Sheet r p) :
    ((lines H D p).filter (fun a => (v,l) ∈ lineSet a)).card = D-H.degree v := by
  let dh := D-H.degree v
  let lift (z : Fin dh) : Line V D p :=
    (v,⟨z.val,z.isLt.trans_le (Nat.sub_le _ _)⟩,l.2 - (l.1.val:ZMod p)*(z.val:ZMod p))
  have eq : ((lines H D p).filter (fun a => (v,l) ∈ lineSet a)) = univ.image lift := by
    ext a
    simp only [mem_filter,mem_lines,mem_lineSet,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨_,h⟩,left,right⟩
      rcases a with ⟨w,j,t⟩
      dsimp at *
      subst w
      refine ⟨⟨j.val,h⟩,?_⟩
      simp only [lift,Prod.mk.injEq,true_and]
      exact sub_eq_iff_eq_add.mpr right
    · rintro ⟨z,rfl⟩
      simp [lift,hv,dh,z.isLt]
  rw [eq,card_image_of_injective _ (fun i j eq => Fin.ext (congrArg (fun a : Line V D p => a.2.1.val) eq))]
  simp [dh]

theorem cover_degree (cap : ∀ v ∈ H.vertices, H.degree v ≤ D) (v : V) (hv : v ∈ H.vertices) (l : Sheet r p) :
    (regularCover H r D p).degree (v,l) = D := by
  unfold IndexedHypergraph.degree
  change (((H.edges ×ˢ univ).disjSum (lines H D p)).filter _).card = D
  rw [filter_disj_card]
  have old : ((H.edges ×ˢ univ).filter (fun z : E × Sheet r p => (v,l) ∈ sheetEdge (H.edge z.1) z.2)).card = H.degree v := by
    have eq : ((H.edges ×ˢ univ).filter (fun z : E × Sheet r p => (v,l) ∈ sheetEdge (H.edge z.1) z.2)) =
        (H.edges.filter (fun e => v ∈ H.edge e)) ×ˢ {l} := by
      ext ⟨e,s⟩; simp [and_assoc,eq_comm]
    rw [eq]; simp [IndexedHypergraph.degree]
  change _ + ((lines H D p).filter (fun a => (v,l) ∈ lineSet a)).card = D
  rw [incident_lines_card H v hv l]
  change ((H.edges ×ˢ univ).filter (fun z : E × Sheet r p => (v,l) ∈ sheetEdge (H.edge z.1) z.2)).card + _ = D
  rw [old,Nat.add_sub_of_le (cap v hv)]

omit [Fintype V] [DecidableEq V] in
private theorem row_inj (hp : r ≤ p) : Function.Injective (fun i : Fin r => (i.val : ZMod p)) := by
  intro i j h
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hp),ZMod.val_natCast_of_lt (j.isLt.trans_le hp)]
    using congrArg ZMod.val h

omit [Fintype V] in
private theorem two_line_points (hr : r ≤ p) (hD : D ≤ p) {a b : Line V D p}
    {u v : V × Sheet r p} (hne : u ≠ v) (au : u ∈ lineSet a) (av : v ∈ lineSet a)
    (bu : u ∈ lineSet b) (bv : v ∈ lineSet b) : a = b := by
  rcases u with ⟨u,i,s⟩; rcases v with ⟨v,j,t⟩
  rcases a with ⟨a,a',a₀⟩; rcases b with ⟨b,b',b₀⟩
  simp only [mem_lineSet] at au av bu bv
  obtain ⟨rfl,ai⟩ := au
  obtain ⟨rfl,aj⟩ := av
  obtain ⟨rfl,bi⟩ := bu
  have bj := bv.2
  have ij : i ≠ j := by
    rintro rfl
    exact hne (by rw [ai,aj])
  have row : (i.val : ZMod p) ≠ j.val := fun eq => ij (row_inj hr eq)
  have coeff : ((i.val : ZMod p)-j.val) * ((a'.val : ZMod p)-b'.val) = 0 := by
    linear_combination (bi-ai) + (aj-bj)
  have sl := sub_eq_zero.mp ((mul_eq_zero.mp coeff).resolve_left (sub_ne_zero.mpr row))
  obtain rfl : a' = b' := row_inj hD sl
  have off : a₀ = b₀ := add_right_cancel (ai.symm.trans bi)
  rw [off]

theorem cover_codegree (hr : r ≤ p) (hD : D ≤ p) {B : ℕ} (hb : 1 ≤ B)
    (hcode : H.maxCodegree ≤ B) : (regularCover H r D p).maxCodegree ≤ B := by
  apply Finset.sup_le
  rintro ⟨u,l⟩ hu
  apply Finset.sup_le
  rintro ⟨v,k⟩ hv
  have hpair := (mem_erase.mp hv).1
  have hU := (mem_product.mp hu).1
  have hV := (mem_product.mp (mem_erase.mp hv).2).1
  unfold IndexedHypergraph.codegree
  rw [show (regularCover H r D p).edges = (H.edges ×ˢ univ).disjSum (lines H D p) from rfl,filter_disj_card]
  let O := (H.edges ×ˢ (univ : Finset (Sheet r p))).filter (fun z =>
    (u,l) ∈ sheetEdge (H.edge z.1) z.2 ∧ (v,k) ∈ sheetEdge (H.edge z.1) z.2)
  let F := (lines H D p).filter (fun z => (u,l) ∈ lineSet z ∧ (v,k) ∈ lineSet z)
  change O.card + F.card ≤ B
  by_cases uv : u=v
  · subst v
    have lk : l ≠ k := fun eq => hpair (by rw [eq])
    have ho : O = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro ⟨e,t⟩ _ ⟨h₁,h₂⟩
      exact lk ((mem_sheetEdge .. |>.mp h₁).2.trans (mem_sheetEdge .. |>.mp h₂).2.symm)
    rw [ho,card_empty,zero_add]
    apply le_trans _ hb
    apply card_le_one.mpr
    intro a ha b hbb
    obtain ⟨au,av⟩ := (mem_filter.mp ha).2
    obtain ⟨bu,bv⟩ := (mem_filter.mp hbb).2
    exact two_line_points hr hD hpair.symm au av bu bv
  · have hf : F = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro a _ ⟨ha,hb⟩
      exact uv ((mem_lineSet .. |>.mp ha).1.trans (mem_lineSet .. |>.mp hb).1.symm)
    rw [hf,card_empty,add_zero]
    apply le_trans _ ((H.codegree_le_maxCodegree hU hV uv).trans hcode)
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨e,t⟩ h
      obtain ⟨he, h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_product.mp he).1,(mem_sheetEdge .. |>.mp h₁).1,(mem_sheetEdge .. |>.mp h₂).1⟩
    · rintro ⟨e,t⟩ he ⟨f,s⟩ hf eq
      obtain rfl : e = f := eq
      have ht := (mem_sheetEdge .. |>.mp (mem_filter.mp he).2.1).2
      have hs := (mem_sheetEdge .. |>.mp (mem_filter.mp hf).2.1).2
      exact congrArg (fun t => (e,t)) (ht.symm.trans hs)

end
end DistinctCycleLengths.HypergraphMatching
