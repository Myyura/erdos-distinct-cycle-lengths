module

public import DistinctCycleLengths.MeshSubdivisionBlock

/-! Splitting a finite labelled graph into cyclic blocks. At a vertex cut
the two smaller vertex sets share at most the cut vertex. Thus splitting
preserves the edge budget and cannot reduce total cycle rank. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.BlockSplit
open Finset Subdivision
open scoped Classical
variable {m n : ℕ} (G : Edges m n)

def Inside (A : Finset (Fin m)) (U : Finset (Fin n)) : Prop :=
  ∀ e ∈ A, (G e).1 ∈ U ∧ (G e).2 ∈ U

def RawBlock (A : Finset (Fin m)) (U : Finset (Fin n)) : Prop :=
  (A.card = 1 ∧ U.card = 1) ∨ ((∀ e ∈ A, (G e).1 ≠ (G e).2) ∧
    ((U.card = 2 ∧ 2 ≤ A.card) ∨
     (3 ≤ U.card ∧ connectedOn G A U = true ∧ ∀ v ∈ U, connectedOn G A (U.erase v) = true)))

/-- A decomposition tree records actual subsets of the original labels.
At a split their edges partition the parent's labels. Rank-zero leaves
can be discarded. -/
inductive Decomposition : Finset (Fin m) → Finset (Fin n) → Prop where
  | trivial {A U} (zero : A.card+1-U.card = 0) : Decomposition A U
  | block {A U} (endpoints : Inside G A U) (graph : RawBlock G A U) : Decomposition A U
  | split {A U A₁ A₂ U₁ U₂} (partition : A₁ ∪ A₂ = A) (disjoint : Disjoint A₁ A₂)
      (rank : A.card+1-U.card ≤ (A₁.card+1-U₁.card) + (A₂.card+1-U₂.card))
      (left : Decomposition A₁ U₁) (right : Decomposition A₂ U₂) : Decomposition A U

private theorem split_at_cut {A : Finset (Fin m)} {U D : Finset (Fin n)} (inside : Inside G A U)
    (small : D.card ≤ 1) (nonempty : (U \ D).Nonempty) (bad : connectedOn G A (U \ D) ≠ true) :
    ∃ A₁ A₂ U₁ U₂, A₁ ∪ A₂ = A ∧ Disjoint A₁ A₂ ∧ Inside G A₁ U₁ ∧ Inside G A₂ U₂ ∧
      U₁.Nonempty ∧ U₂.Nonempty ∧ U₁.card < U.card ∧ U₂.card < U.card ∧
      A.card+1-U.card ≤ (A₁.card+1-U₁.card) + (A₂.card+1-U₂.card) := by
  have fail : ¬ ∀ T : Finset (Fin n), ((U \ D) ∩ T).Nonempty → ((U \ D) \ T).Nonempty →
      ∃ e ∈ A, (G e).1 ∈ U \ D ∧ (G e).2 ∈ U \ D ∧ ((G e).1 ∈ T ↔ (G e).2 ∉ T) :=
    fun cuts => bad (by rw [connectedOn,decide_eq_true_eq]; exact ⟨nonempty,cuts⟩)
  push Not at fail
  obtain ⟨T,⟨a,ha⟩,⟨b,hb⟩,nc⟩ := fail
  let V₁ := U.filter (fun w => w ∈ D ∨ w ∈ T)
  let V₂ := U.filter (fun w => w ∈ D ∨ w ∉ T)
  have ia := mem_inter.mp ha
  have ib := mem_sdiff.mp hb
  have a₁ : a ∈ V₁ := mem_filter.mpr ⟨(mem_sdiff.mp ia.1).1,Or.inr ia.2⟩
  have a₂ : a ∉ V₂ := by simp [V₂,(mem_sdiff.mp ia.1).2,ia.2]
  have b₁ : b ∉ V₁ := by simp [V₁,(mem_sdiff.mp ib.1).2,ib.2]
  have b₂ : b ∈ V₂ := mem_filter.mpr ⟨(mem_sdiff.mp ib.1).1,Or.inr ib.2⟩
  have uc : V₁ ∪ V₂ = U := by ext w; simp [V₁,V₂]; tauto
  have intersect : V₁ ∩ V₂ ⊆ D := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hw
    exact Or.elim (mem_filter.mp h₁).2 id fun ht => (mem_filter.mp h₂).2.resolve_right (fun h => h ht)
  have c₁ : V₁.card < U.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun eq => b₁ (eq ▸ (mem_sdiff.mp ib.1).1)⟩)
  have c₂ : V₂.card < U.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun eq => a₂ (eq ▸ (mem_sdiff.mp ia.1).1)⟩)
  let A₁ := A.filter (fun e => (G e).1 ∈ V₁ ∧ (G e).2 ∈ V₁)
  let A₂ := A \ A₁
  have inc₁ : Inside G A₁ V₁ := fun e he => (mem_filter.mp he).2
  have inc₂ : Inside G A₂ V₂ := by
    intro e he
    obtain ⟨he,hout⟩ := mem_sdiff.mp he
    obtain ⟨hu,hv⟩ := inside e he
    have hcross := nc e he
    simp only [A₁,mem_filter,he,true_and,V₁,V₂,hu,hv,mem_sdiff,mem_filter] at hout hcross ⊢
    tauto
  have ea : A₁ ∪ A₂ = A := union_sdiff_of_subset (filter_subset ..)
  have ed : Disjoint A₁ A₂ := disjoint_sdiff
  have vs := card_union_add_card_inter V₁ V₂
  rw [uc] at vs
  have vx := (card_le_card intersect).trans small
  have es := card_union_of_disjoint ed
  rw [ea] at es
  exact ⟨A₁,A₂,V₁,V₂,ea,ed,inc₁,inc₂,⟨a,a₁⟩,⟨b,b₂⟩,c₁,c₂,by omega⟩

theorem decompose (A : Finset (Fin m)) (U : Finset (Fin n)) (inside : Inside G A U)
    (ne : U.Nonempty) : Decomposition G A U := by
  classical
  by_cases zero : A.card+1-U.card = 0
  · exact .trivial zero
  by_cases loops : ∃ e ∈ A, (G e).1 = (G e).2
  · obtain ⟨e,he,loop⟩ := loops
    have count := card_erase_of_mem he
    have cardpos := card_pos.mpr ⟨e,he⟩
    apply Decomposition.split (A₁ := {e}) (A₂ := A.erase e) (U₁ := {(G e).1}) (U₂ := U)
    · ext f; by_cases h : f=e <;> simp [h,he]
    · simp
    · simp only [card_singleton,count]; omega
    · apply Decomposition.block
      · intro f hf; rw [mem_singleton.mp hf]; simp [loop]
      · exact Or.inl ⟨card_singleton _,card_singleton _⟩
    · exact decompose (A.erase e) U (fun f hf => inside f (mem_of_mem_erase hf)) ne
  push Not at loops
  have large : 2 ≤ U.card := by
    by_contra! small
    have eq : U.card = 1 := by have := card_pos.mpr ne; omega
    obtain ⟨v,hv⟩ := card_eq_one.mp eq
    have nonempty : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩ := nonempty
    obtain ⟨h₁,h₂⟩ := inside e he
    rw [hv,mem_singleton] at h₁ h₂
    exact loops e he (h₁.trans h₂.symm)
  by_cases two : U.card = 2
  · exact .block inside (Or.inr ⟨loops,Or.inl ⟨two,by omega⟩⟩)
  have big : 3 ≤ U.card := by omega
  by_cases good : connectedOn G A U = true ∧ ∀ v ∈ U, connectedOn G A (U.erase v) = true
  · exact .block inside (Or.inr ⟨loops,Or.inr ⟨big,good⟩⟩)
  have cut : ∃ D : Finset (Fin n), D.card ≤ 1 ∧ (U \ D).Nonempty ∧ connectedOn G A (U \ D) ≠ true := by
    by_cases full : connectedOn G A U = true
    · have bad : ¬ ∀ v ∈ U, connectedOn G A (U.erase v) = true := fun h => good ⟨full,h⟩
      push Not at bad
      obtain ⟨v,hv,bad⟩ := bad
      refine ⟨{v},by simp,?_,by simpa [sdiff_singleton_eq_erase] using bad⟩
      rw [sdiff_singleton_eq_erase,← card_pos,card_erase_of_mem hv]
      omega
    · exact ⟨∅,by simp,by simpa using ne,by simpa using full⟩
  obtain ⟨D,small,hn,bad⟩ := cut
  obtain ⟨L,R,V,W,ea,ed,il,ir,nl,nr,vl,vr,rank⟩ := split_at_cut G inside small hn bad
  have leL : L.card ≤ A.card := card_le_card (ea ▸ subset_union_left)
  have leR : R.card ≤ A.card := card_le_card (ea ▸ subset_union_right)
  exact .split ea ed rank (decompose L V il nl) (decompose R W ir nr)
termination_by A.card + U.card
decreasing_by all_goals omega

end DistinctCycleLengths.Mesh.BlockSplit
