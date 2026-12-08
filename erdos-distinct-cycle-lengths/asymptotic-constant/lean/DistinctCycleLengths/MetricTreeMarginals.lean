module

public import DistinctCycleLengths.MetricSpanningTrees
public import DistinctCycleLengths.TreeBound

/-! Weighted spanning-tree exchange and the first two parts of Lemma 5.2. -/
@[expose] public section
namespace DistinctCycleLengths.MetricTrees
open Finset Mesh Mesh.Subdivision
open scoped Classical
noncomputable section
variable {m n : ℕ} (G : Edges m n) (x : Fin m → ℝ)

def weight (T : Finset (Fin m)) : ℝ := ∏ e ∈ T, (x e)⁻¹

def Z := ∑ T ∈ trees G, weight x T

def mass (P : Finset (Fin m) → Prop) [DecidablePred P] := ∑ T ∈ (trees G).filter P, weight x T

def rho (e : Fin m) := mass G x (e ∉ ·) / Z G x

def probability (c : Finset (Fin m)) := mass G x (fun T => (c \ T).card = 1) / Z G x

def completion (c : Finset (Fin m)) := ∑ U ∈ (unicyclic G).filter (c ⊆ ·), weight x U

def witness (c : Finset (Fin m)) (e : Fin m) := mass G x (fun T => c \ T = {e})

theorem weight_pos (hx : ∀ e, 0 < x e) (T) : 0 < weight x T :=
  prod_pos fun e _ => inv_pos.mpr (hx e)

theorem Z_pos (hc : spans G univ) (hx : ∀ e, 0 < x e) : 0 < Z G x := by
  obtain ⟨T,hT,-⟩ := exists_tree_subset G hc
  exact sum_pos' (fun t _ => (weight_pos x hx t).le) ⟨T,hT,weight_pos x hx T⟩

theorem mass_if (P : Finset (Fin m) → Prop) [DecidablePred P] :
    mass G x P = ∑ T ∈ trees G, if P T then weight x T else 0 := by
  rw [mass,sum_filter]

private theorem singleton_missing {T c : Finset (Fin m)} {e} (h : c \ T = {e}) : e ∈ c ∧ e ∉ T := by
  apply mem_sdiff.mp; rw [h]; exact mem_singleton_self _

theorem witness_eq (hx : ∀ e, 0 < x e) {c} (hc : c ∈ cycles G) (e) :
    witness G x c e = if e ∈ c then x e * completion G x c else 0 := by
  by_cases he : e ∈ c
  · rw [ite_eq_left he,completion,mul_sum]
    unfold witness mass
    refine sum_bij' (fun T _ => insert e T) (fun U _ => U.erase e) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hT,miss⟩ := mem_filter.mp hT
      obtain ⟨conn,tr⟩ := (mem_trees G).mp hT
      have en := (singleton_missing miss).2
      refine mem_filter.mpr ⟨(mem_unicyclic G).mpr ⟨spans_mono G conn (subset_insert ..),?_⟩,?_⟩
      · simpa only [card_insert_of_notMem en] using tr
      · intro f hf
        by_cases hfT : f ∈ T
        · exact mem_insert_of_mem hfT
        · have h : f ∈ c \ T := mem_sdiff.mpr ⟨hf,hfT⟩
          rw [miss] at h
          exact mem_insert.mpr (.inl (mem_singleton.mp h))
    · intro U hU
      obtain ⟨hU,sub⟩ := mem_filter.mp hU
      obtain ⟨conn,card⟩ := (mem_unicyclic G).mp hU
      refine mem_filter.mpr ⟨(mem_trees G).mpr ⟨erase_cycle_spans G conn hc sub he,?_⟩,?_⟩
      · have hcard := card_erase_add_one (sub he)
        exact hcard.trans card
      · ext f
        by_cases fe : f = e
        · subst f; simp [he]
        · by_cases hin : f ∈ c
          · simp [fe,hin,sub hin]
          · simp [fe,hin]
    · intro T h
      exact erase_insert (singleton_missing (mem_filter.mp h).2).2
    · intro U h
      exact insert_erase ((mem_filter.mp h).2 he)
    · intro T h
      have en := (singleton_missing (mem_filter.mp h).2).2
      rw [weight,weight,prod_insert en,← mul_assoc,mul_inv_cancel₀ (hx e).ne',one_mul]
  · rw [ite_eq_right he,witness,mass_if]
    exact sum_eq_zero (fun T _ => ite_eq_right (fun h => he (singleton_missing h).1))

theorem absent_witnesses (e : Fin m) :
    mass G x (e ∉ ·) = ∑ c ∈ cycles G, witness G x c e := by
  simp only [witness,mass_if]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  by_cases en : e ∉ T
  · obtain ⟨s,⟨hs,sm⟩,uniq⟩ := tree_exchange_cycle G hT en
    rw [ite_eq_left en,sum_eq_single s]
    · simp [sm]
    · intro t ht ne; exact ite_eq_right (fun h => ne (uniq t ⟨ht,h⟩))
    · exact fun hn => (hn hs).elim
  · rw [ite_eq_right en]
    exact (sum_eq_zero fun _ _ => ite_eq_right (fun h => en (singleton_missing h).2)).symm

private theorem fundamental_row (T c : Finset (Fin m)) (S : Finset (Fin m)) (sub : c ⊆ S) :
    (if (c \ T).card = 1 then weight x T else 0) =
      ∑ e ∈ S, if c \ T = {e} then weight x T else 0 := by
  by_cases h : (c \ T).card = 1
  · obtain ⟨e,he⟩ := card_eq_one.mp h
    rw [ite_eq_left h,sum_eq_single e]
    · simp [he]
    · intro f _ hfe; exact ite_eq_right (fun hf => hfe (singleton_inj.mp (hf.symm.trans he)))
    · exact fun hn => (hn (sub (singleton_missing he).1)).elim
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun _ _ => ite_eq_right (fun he => h (by rw [he,card_singleton]))).symm

theorem fundamental_witnesses (c S : Finset (Fin m)) (sub : c ⊆ S) :
    mass G x (fun T => (c \ T).card = 1) = ∑ e ∈ S, witness G x c e := by
  simp only [witness,mass_if]
  rw [sum_comm]
  exact sum_congr rfl (fun T _ => fundamental_row x T c S sub)

theorem fundamental_mass (hx : ∀ e, 0 < x e) {c} (hc : c ∈ cycles G) :
    mass G x (fun T => (c \ T).card = 1) = (∑ e ∈ c, x e) * completion G x c := by
  rw [fundamental_witnesses G x c c Subset.rfl,sum_mul]
  exact sum_congr rfl fun e he => (witness_eq G x hx hc e).trans (ite_eq_left he)

theorem length_pos (hx : ∀ e, 0 < x e) {c} (hc : c ∈ cycles G) : 0 < ∑ e ∈ c, x e :=
  sum_pos (fun e _ => hx e) ((mem_cycles_iff ..).mp hc).1.1

theorem edge_marginal (hx : ∀ e, 0 < x e) (e : Fin m) :
    (∑ c ∈ cycles G, if e ∈ c then probability G x c * x e / (∑ f ∈ c, x f) else 0) = rho G x e := by
  rw [rho,absent_witnesses,sum_div]
  apply sum_congr rfl
  intro c hc
  rw [witness_eq G x hx hc e]
  by_cases he : e ∈ c
  · simp only [ite_eq_left he,probability,fundamental_mass G x hx hc,div_eq_mul_inv]
    field_simp [(length_pos G x hx hc).ne']
  · simp [he]

theorem rank_sum (hconn : spans G univ) (hx : ∀ e, 0 < x e) :
    (∑ c ∈ cycles G, probability G x c) = (m+1-n : ℕ) := by
  rw [show (∑ c ∈ cycles G, probability G x c) =
      (∑ c ∈ cycles G, mass G x (fun T => (c \ T).card = 1)) / Z G x by rw [sum_div]; rfl]
  apply (div_eq_iff (Z_pos G x hconn hx).ne').mpr
  calc
    _ = ∑ e, ∑ c ∈ cycles G, witness G x c e := by
      simp_rw [fundamental_witnesses G x _ univ (subset_univ _)]
      exact sum_comm
    _ = ∑ e, mass G x (e ∉ ·) := sum_congr rfl (fun e _ => (absent_witnesses G x e).symm)
    _ = ∑ T ∈ trees G, ∑ e, if e ∉ T then weight x T else 0 := by
      simp only [mass_if]; rw [sum_comm]
    _ = _ := by
      unfold Z
      rw [mul_sum]
      apply sum_congr rfl
      intro T ht
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      congr 1
      have sz := ((mem_trees G).mp ht).2
      have compl : (univ.filter (fun e : Fin m => e ∉ T)).card = m - T.card := by
        rw [filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      rw [compl,show m-T.card = m+1-n by omega]

theorem rho_pos (hc : spans G univ) (hx : ∀ e, 0 < x e) {c} (hcy : c ∈ cycles G) {e} (he : e ∈ c) :
    0 < rho G x e := by
  obtain ⟨T,ht,hsub⟩ := exists_tree_subset G (erase_cycle_spans G hc hcy (subset_univ _) he)
  have en : e ∉ T := fun h => (notMem_erase _ _) (hsub h)
  exact div_pos (sum_pos' (fun t _ => (weight_pos x hx t).le)
    ⟨T,mem_filter.mpr ⟨ht,en⟩,weight_pos x hx T⟩) (Z_pos G x hc hx)

theorem tree_cost (hc : spans G univ) (hx : ∀ e, 0 < x e) :
    (∑ c ∈ cycles G, probability G x c * ((∑ e ∈ c, x e)/(∑ e ∈ c, rho G x e))) ≤ ∑ e, x e := by
  let C := ↥(cycles G)
  let ed (c : C) := c.val
  let p (c : C) := probability G x c.val
  let len (c : C) := ∑ e ∈ c.val, x e
  have cost := TreeBound.weightedTreeCost ed x (rho G x) p len (fun _ => rfl)
    (fun e => (hx e).le) (fun c => length_pos G x hx c.property)
    (fun c => div_nonneg (sum_nonneg fun T _ => (weight_pos x hx T).le) (Z_pos G x hc hx).le)
    (fun c e he => rho_pos G x hc hx c.property he)
    (fun e => (sum_coe_sort (cycles G) (fun c => if e ∈ c then probability G x c * x e / (∑ f ∈ c, x f) else 0)).trans
      (edge_marginal G x hx e))
  exact (sum_coe_sort (cycles G) (fun c => probability G x c * ((∑ e ∈ c, x e)/(∑ e ∈ c, rho G x e)))).symm.trans_le cost

end
end DistinctCycleLengths.MetricTrees
