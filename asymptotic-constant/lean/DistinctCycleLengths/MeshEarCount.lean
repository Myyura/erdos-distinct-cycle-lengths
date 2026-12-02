module

public import DistinctCycleLengths.MeshChordGraph
public import DistinctCycleLengths.MeshGeodesic
public import Mathlib.Data.Sym.Card

/-! A pair of cotree edges gives an induced path in the fundamental cycle
overlap graph. Its binary sum is a simple cycle, and its support on the
cotree determines the two ends. -/

@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount

open Finset Subdivision
open scoped BigOperators Classical
noncomputable section

variable {m n : ℕ} {G : Edges m n}

private theorem meets_pair (b : ForestBasis G) {a z : Chord b} (p : InducedPath (overlapGraph b) a z)
    (i : Fin p.length) :
    ∃ e : Fin m, ∀ j ∈ pathSet p, e ∈ b.fund j ↔ j = p.vertex i.castSucc ∨ j = p.vertex i.succ := by
  let u := p.vertex i.castSucc
  let v := p.vertex i.succ
  have edge : (overlapGraph b).Adj u v := (p.adj ..).mpr (Or.inl rfl)
  obtain ⟨e,eu,ev⟩ := edge.2
  refine ⟨e,?_⟩
  intro j hj
  obtain ⟨l,_,rfl⟩ := mem_image.mp hj
  constructor
  · intro hm
    by_contra! h
    have d1 := (p.adj l i.castSucc).mp ⟨h.1,e,hm,eu⟩
    have d2 := (p.adj l i.succ).mp ⟨h.2,e,hm,ev⟩
    simp at d1 d2
    omega
  · rintro (eq|eq)
    · exact eq ▸ eu
    · exact eq ▸ ev

private theorem pair_sum (b : ForestBasis G) (I : Finset (Chord b)) {u v : Chord b}
    (e : Fin m) (huv : u ≠ v) (h : ∀ j ∈ I, e ∈ b.fund j ↔ j = u ∨ j = v) :
    (∑ j ∈ I, chi (b.fund j) e) = chi I u + chi I v := by
  calc
    _ = ∑ j ∈ I, ((if j = u then 1 else 0) + (if j = v then 1 else 0) : ZMod 2) := by
      refine sum_congr rfl fun j hj => ?_
      by_cases h1 : j = u <;> by_cases h2 : j = v <;> simp_all [chi]
    _ = _ := by rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']; rfl

theorem path_minimal (b : ForestBasis G) {a z : Chord b} (p : InducedPath (overlapGraph b) a z) :
    MinimalEven G (assemble b (pathSet p)) := by
  let P := pathSet p
  let A := assemble b P
  have projection : coordinates b A = P := coordinates_assemble b P
  have pne : P.Nonempty := ⟨p.vertex 0,mem_image_of_mem _ (mem_univ _)⟩
  have ane : A.Nonempty := by
    by_contra! ha
    have h : coordinates b A = ∅ := by simp [coordinates,ha]
    exact pne.ne_empty (projection.symm.trans h)
  refine ⟨ane,assemble_even b _,?_⟩
  intro t sub te
  let J := coordinates b t
  have inc : J ⊆ P := by
    rw [← projection]
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hi).2⟩
  have adjacent (i : Fin p.length) : p.vertex i.castSucc ∈ J ↔ p.vertex i.succ ∈ J := by
    obtain ⟨e,hit⟩ := meets_pair b p i
    let u := p.vertex i.castSucc
    let v := p.vertex i.succ
    have uv : u ≠ v := fun eq => (by have h := congrArg Fin.val (p.injective eq); simp at h)
    have hu : u ∈ P := mem_image_of_mem _ (mem_univ _)
    have hv : v ∈ P := mem_image_of_mem _ (mem_univ _)
    have zero : chi A e = 0 := by
      rw [chi_assemble,pair_sum b P e uv hit]
      simp [chi,hu,hv,ZModModule.add_self]
    have et : e ∉ t := fun et => (show e ∉ A by simpa [chi] using zero) (sub et)
    have zt : chi (assemble b J) e = 0 := by
      change chi (assemble b (coordinates b t)) e = 0; rw [reconstruct b te]; simp [chi,et]
    rw [chi_assemble,pair_sum b J e uv (fun j hj => hit j (inc hj))] at zt
    change u ∈ J ↔ v ∈ J
    by_cases h1 : u ∈ J <;> by_cases h2 : v ∈ J <;> simp_all [chi]
  have same (i : Fin (p.length+1)) : p.vertex 0 ∈ J ↔ p.vertex i ∈ J := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (adjacent i)
  by_cases hz : p.vertex 0 ∈ J
  · right
    have eq : J = P := by
      apply Subset.antisymm inc
      rintro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact (same i).mp hz
    exact even_determined b te (assemble_even b P) (eq.trans projection.symm)
  · left
    have eq : J = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp (inc hj)
      exact hz ((same i).mpr hj)
    rw [← reconstruct b te]
    change assemble b J = ∅
    simp [eq,assemble]

theorem choose_bound (G : Edges m n) (hg : isCyclicBlock G = true) (hn : 0 < n) :
    (m + 1 - n + 1).choose 2 ≤ (cycles G).card := by
  obtain ⟨b⟩ := exists_forest_basis G
  have ex (pair : Sym2 (Chord b)) : ∃ s ∈ cycles G,
      ∀ e, e ∈ pair ↔ IsEnd (overlapGraph b) (coordinates b s) e := by
    induction pair using Sym2.ind with
    | h a z =>
      obtain ⟨p⟩ := exists_induced_path (overlap_preconnected b hg a z)
      let P := pathSet p
      refine ⟨assemble b P, (mem_cycles_iff G _).mpr (minimal_cycle (path_minimal b p)),?_⟩
      intro e
      rw [coordinates_assemble]
      exact (Sym2.mem_iff ..).trans (path_ends p e).symm
  choose f hf ends using ex
  let code (p : Sym2 (Chord b)) : ↥(cycles G) := ⟨f p,hf p⟩
  have inj : Function.Injective code := by
    intro p q eq
    have h : f p = f q := congrArg Subtype.val eq
    exact Sym2.ext fun i => by rw [ends,ends,h]
  have count := Fintype.card_le_of_injective code inj
  rw [Sym2.card,Fintype.card_coe] at count
  exact (Nat.choose_le_choose 2 (Nat.add_le_add_right (chords_card b hn) 1)).trans count

theorem cyclic_block_cycle_count (G : Edges m n) (hg : isCyclicBlock G = true) :
    (m+1-n) * ((m+1-n)+1) / 2 ≤ (cycles G).card := by
  have hn : 0 < n := by
    simp only [isCyclicBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hg
    rcases hg with ⟨-,rfl⟩|⟨-,⟨rfl,-⟩|⟨⟨hn,-⟩,-⟩⟩ <;> omega
  have h := choose_bound G hg hn
  simpa [Nat.choose_two_right,Nat.mul_comm] using h

theorem catalogue_rank_bound {k : ℕ} (b : MeshBlock k) : blockRank b ≤ 8*k := by
  have h := b.property
  simp only [catalogue,mem_filter,mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq] at h
  have est := cyclic_block_cycle_count b.val.2.2 h.1.1
  change (blockRank b)*((blockRank b)+1)/2 ≤ _ at est
  have hq := h.1.2
  by_contra! hbad
  have hh : blockRank b * (blockRank b + 1) < 2*(k^2+1) := by omega
  nlinarith [Nat.mul_self_le_mul_self hbad]

theorem fourfold_refinement {k : ℕ} (hk : 0 < k) :
    meshValue k + (1 / (2*(k:ℝ)) - 1/(16*(k:ℝ)^2)) ≤ meshValue (4*k) := by
  apply fourfold_refinement_of_rows hk
  apply subdivision_rows_of_bounds hk catalogue_rank_bound
  intro b d
  apply unitGraph_isCyclicBlock
  have h := b.property
  simp only [catalogue,mem_filter,mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

end
end DistinctCycleLengths.Mesh.EarCount
