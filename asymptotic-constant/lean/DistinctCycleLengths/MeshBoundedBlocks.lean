module

public import DistinctCycleLengths.MeshRoundedGraph

/-! The rounding hypothesis concerns maximal cyclic blocks, so one source
graph may have arbitrarily many cycles spread across several blocks. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.BlockSplit
open Finset Subdivision EarCount
open scoped Classical BigOperators
noncomputable section
variable {m n k : ℕ} (G : Edges m n)

def cyclicSupport (A : Finset (Fin m)) : Prop :=
  ∃ U : Finset (Fin n), Inside G A U ∧ RawBlock G A U

/-- Cycles are counted by their original edge labels in each maximal
cyclic block, regardless of how many other blocks meet it at cut vertices. -/
def BoundedBlocks (k : ℕ) : Prop :=
  ∀ A, cyclicSupport G A → (∀ B, cyclicSupport G B → A ⊆ B → B = A) →
    ((cycles G).filter (· ⊆ A)).card ≤ k^2

theorem boundedBlocks_of_count (h : (cycles G).card ≤ k^2) : BoundedBlocks G k :=
  fun _ _ _ => (card_filter_le ..).trans h

theorem inside_bound (bounded : BoundedBlocks G k) {A : Finset (Fin m)}
    (good : cyclicSupport G A) : ((cycles G).filter (· ⊆ A)).card ≤ k^2 := by
  let sets := univ.filter (fun B => cyclicSupport G B ∧ A ⊆ B)
  have ha : A ∈ sets := mem_filter.mpr ⟨mem_univ _,good,Subset.rfl⟩
  obtain ⟨B,hB,maximal⟩ := exists_max_image sets card ⟨A,ha⟩
  obtain ⟨bb,sub⟩ := (mem_filter.mp hB).2
  have maxB : ∀ C, cyclicSupport G C → B ⊆ C → C = B := by
    intro C hc inc
    exact (eq_of_subset_of_card_le inc (maximal C (mem_filter.mpr ⟨mem_univ _,hc,sub.trans inc⟩))).symm
  apply le_trans _ (bounded B bb maxB)
  exact card_le_card fun s hs =>
    mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.trans sub⟩

variable (w : Fin m → ℕ)
def restrictedSlot (A : Finset (Fin m)) (j : ℕ) :=
  (cycles G).filter (fun C => C ⊆ A ∧ ∑ i ∈ C, w i = j)

theorem leaf_estimates {A : Finset (Fin m)} {U : Finset (Fin n)} (inside : Inside G A U) :
    (cycles (encoded G inside)).card ≤ ((cycles G).filter (· ⊆ A)).card ∧
    ∀ j, roundedSlot (encoded G inside) (w ∘ edgeEmbedding A) j ≤ (restrictedSlot G w A j).card := by
  let e := edgeEmbedding A
  have inc (s : Finset (Fin A.card)) : s.map e ⊆ A := by
    intro i hi; obtain ⟨a,-,rfl⟩ := mem_map.mp hi
    exact (A.equivFin.symm a).property
  let f (s : ↥(cycles (encoded G inside))) : ↥((cycles G).filter (· ⊆ A)) :=
    ⟨s.val.map e,mem_filter.mpr ⟨encoded_cycle G inside s.property,inc _⟩⟩
  have fi : Function.Injective f := fun a b eq => Subtype.ext (map_injective e (congrArg Subtype.val eq))
  refine ⟨by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f fi,?_⟩
  intro j
  let z (s : ↥((cycles (encoded G inside)).filter (fun S => ∑ a ∈ S, (w ∘ e) a = j))) :
      ↥(restrictedSlot G w A j) :=
    ⟨s.val.map e,mem_filter.mpr ⟨encoded_cycle G inside (mem_filter.mp s.property).1,
      inc _,by simpa [Function.comp_def] using (mem_filter.mp s.property).2⟩⟩
  have inj : Function.Injective z := fun a b eq => Subtype.ext (map_injective e (congrArg Subtype.val eq))
  simpa only [roundedSlot,Fintype.card_coe] using Fintype.card_le_of_injective z inj

private theorem slots_union {A B : Finset (Fin m)} (dis : Disjoint A B) (j) :
    (restrictedSlot G w A j).card + (restrictedSlot G w B j).card ≤
      (restrictedSlot G w (A ∪ B) j).card := by
  have ds : Disjoint (restrictedSlot G w A j) (restrictedSlot G w B j) := disjoint_left.mpr fun s ha hb => by
    obtain ⟨hc,ia,-⟩ := mem_filter.mp ha
    have ib := (mem_filter.mp hb).2.1
    obtain ⟨e,he⟩ := ((mem_cycles_iff _ _).mp hc).1.1
    exact disjoint_left.mp dis (ia he) (ib he)
  rw [← card_union_of_disjoint ds]
  refine card_le_card fun s hs => ?_
  rcases mem_union.mp hs with ha|hb
  · obtain ⟨hc,sub,eq⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hc,sub.trans subset_union_left,eq⟩
  · obtain ⟨hc,sub,eq⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hc,sub.trans subset_union_right,eq⟩

private theorem rows_from_source_blocks (hk : 0 < k) (bounded : BoundedBlocks G k)
    (P : ∀ {a b : ℕ},Edges a b → Prop)
    (allow : ∀ {A U} (h : Inside G A U) (F Z : Finset (Fin A.card))
      (_ : Independent (encoded G h) F) (_ : F⊆Z) (d : Fin (Fintype.card (PosEdges Z))→ℕ)
      (_ : ∀e∈F,(w ∘ edgeEmbedding A) e=0) (_ : ∀i,d i+1=positiveWeight (w ∘ edgeEmbedding A) Z i)
      {S V} (inside : Inside (unitGraph (quotientCode (encoded G h) F Z) d) S V),P (encoded _ inside))
    {A : Finset (Fin m)} {U : Finset (Fin n)} (p : Decomposition G A U) :
    ∃ z : MeshBlock k → ℕ, (∀ b,0<z b → P b.val.2.2) ∧ (∀ j, load z j ≤ (restrictedSlot G w A (j.val+1)).card) ∧
      2*k*(A.card+1-U.card)+edgeBill z ≤ (∑ e ∈ A, w e) + 2*k*(rankBill z + (restrictedSlot G w A 0).card) := by
  induction p with
  | trivial zero =>
    exact ⟨0,by simp,by simp [load],by simp [zero,edgeBill]⟩
  | @block A U inside raw =>
    have hn : 0 < U.card := by
      rcases raw with ⟨-,h⟩|⟨-,⟨h,-⟩|⟨h,-⟩⟩ <;> omega
    obtain ⟨bound,slots⟩ := leaf_estimates G w inside
    have bc := bound.trans (inside_bound G bounded ⟨U,inside,raw⟩)
    obtain ⟨z,good,cap,bill⟩ := sample_rows_supported_at (encoded G inside) (w ∘ edgeEmbedding A) P (allow inside) hk hn bc
    refine ⟨z,good,fun j => (cap j).trans (slots _),?_⟩
    have eq : (∑ i : Fin A.card, (w ∘ edgeEmbedding A) i) = ∑ e ∈ A, w e := by
      rw [← sum_coe_sort A w]
      exact A.equivFin.symm.sum_comp (fun e => w e.val)
    rw [eq] at bill
    exact bill.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (slots 0) _)) _)
  | @split A U L R V W eq dis rank _ _ left right =>
    obtain ⟨x,gx,cx,bx⟩ := left
    obtain ⟨y,gy,cy,by'⟩ := right
    let z (i : MeshBlock k) := x i + y i
    have plus (f : MeshBlock k → ℕ) : (∑ i, z i * f i) = (∑ i, x i * f i) + ∑ i, y i*f i := by
      simp [z,add_mul,sum_add_distrib]
    refine ⟨z,fun i hi => ?_,fun j => ?_,?_⟩
    · change 0<x i+y i at hi
      rcases Nat.add_pos_iff_pos_or_pos.mp hi with h|h
      · exact gx i h
      · exact gy i h
    · rw [load,plus,← eq]
      exact (Nat.add_le_add (cx j) (cy j)).trans (slots_union G w dis _)
    · rw [edgeBill,rankBill,plus,plus]
      have h₁ := Nat.mul_le_mul_left (2*k) rank
      have h₂ := Nat.mul_le_mul_left (2*k) (slots_union G w dis 0)
      have edge := sum_union (f := w) dis
      rw [eq] at edge h₂
      unfold edgeBill rankBill at bx by'
      simp only [Nat.mul_add] at h₁ h₂ bx by' ⊢
      omega

theorem sample_rows_bounded_supported (hk : 0 < k) (hn : 0 < n) (bounded : BoundedBlocks G k)
    (P : ∀ {a b : ℕ},Edges a b → Prop)
    (allow : ∀ {A U} (h : Inside G A U) (F Z : Finset (Fin A.card))
      (_ : Independent (encoded G h) F) (_ : F⊆Z) (d : Fin (Fintype.card (PosEdges Z))→ℕ)
      (_ : ∀e∈F,(w ∘ edgeEmbedding A) e=0) (_ : ∀i,d i+1=positiveWeight (w ∘ edgeEmbedding A) Z i)
      {S V} (inside : Inside (unitGraph (quotientCode (encoded G h) F Z) d) S V),P (encoded _ inside)) :
    ∃ z : MeshBlock k → ℕ, (∀ b,0<z b → P b.val.2.2) ∧ (∀ j, load z j ≤ roundedSlot G w (j.val+1)) ∧
      2*k*(m+1-n)+edgeBill z ≤ (∑ e,w e) + 2*k*(rankBill z + roundedSlot G w 0) := by
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  simpa [restrictedSlot,roundedSlot] using rows_from_source_blocks G w hk bounded P allow
    (decompose G univ univ (fun _ _ => ⟨mem_univ _,mem_univ _⟩) ne)

theorem sample_rows_bounded (hk : 0 < k) (hn : 0 < n) (bounded : BoundedBlocks G k) :
    ∃ z : MeshBlock k → ℕ, (∀ j, load z j ≤ roundedSlot G w (j.val+1)) ∧
      2*k*(m+1-n)+edgeBill z ≤ (∑ e,w e) + 2*k*(rankBill z + roundedSlot G w 0) := by
  obtain ⟨z,_,slots,bill⟩ := sample_rows_bounded_supported G w hk hn bounded (fun _ => True)
    (fun {_ _} _ _ _ _ _ _ _ _ {_ _} _ => trivial)
  exact ⟨z,slots,bill⟩

end
end DistinctCycleLengths.Mesh.BlockSplit
