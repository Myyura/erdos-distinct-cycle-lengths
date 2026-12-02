module
public import DistinctCycleLengths.NumericalTheorem

/-! Type changes, disjoint unions and budgets for the finite metric
families that occur during structural exhaustion. -/
@[expose] public section
namespace DistinctCycleLengths.MetricFamily
open Finset MeasureTheory
open scoped Classical

def reindex {I J : Type*} (F : MetricFamily I) (e : J ≃ I) : MetricFamily J :=
  ⟨fun j => F.edges (e j),fun j => F.vertices (e j),fun j => F.graph (e j),fun j => F.law (e j)⟩

theorem reindex_rank {I J : Type*} [Fintype I] [Fintype J] (F : MetricFamily I) (e : J ≃ I) :
    (F.reindex e).integratedRank = F.integratedRank :=
  e.sum_comp (fun i => ((F.edges i+1-F.vertices i:ℕ):ℝ)*(F.law i).real Set.univ)

theorem reindex_cost {I J : Type*} [Fintype I] [Fintype J] (F : MetricFamily I) (e : J ≃ I) :
    (F.reindex e).integratedCost = F.integratedCost :=
  e.sum_comp (fun i => ∫ w, lengthOn univ w ∂F.law i)

theorem reindex_cycles {I J : Type*} [Fintype I] [Fintype J] (F : MetricFamily I) (e : J ≃ I) :
    (F.reindex e).cycleMeasure = F.cycleMeasure :=
  e.sum_comp (fun i => ∑ c ∈ Mesh.cycles (F.graph i), (F.law i).map (lengthOn c))

theorem capacity_rank_bound {I : Type*} [Fintype I] (F : MetricFamily I) (h : F.Admissible)
    (cap : F.cycleMeasure ≤ volume) : F.integratedRank^2 ≤ sharpCoefficient^2*F.integratedCost := by
  have none (hm : ¬0<F.integratedCost) : F.integratedRank=0 ∧ F.integratedCost=0 := by
    have ge (i) : 0 ≤ ∫ w, lengthOn univ w ∂F.law i :=
      integral_nonneg_of_ae ((h i).2.2.1.mono (fun w pos => sum_nonneg (fun e _ => (pos e).le)))
    have zero := le_antisymm (le_of_not_gt hm) (sum_nonneg fun i _ => ge i)
    refine ⟨sum_eq_zero (fun i _ => ?_),zero⟩
    by_cases em : F.edges i=0
    · obtain ⟨v,_⟩ := ((Mesh.Subdivision.cut_iff_vertex _ _).mp (h i).2.1).1
      have hv := v.isLt
      simp [em,show 1-F.vertices i=0 by omega]
    · have comp : (∫ w, lengthOn univ w ∂F.law i) = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun j _ => ge j)).mp zero i (mem_univ _)
      have vanish := (integral_eq_zero_iff_of_nonneg_ae ((h i).2.2.1.mono
        (fun w pos => sum_nonneg (fun e _ => (pos e).le))) (h i).2.2.2).mp comp
      let e : Fin (F.edges i) := ⟨0,Nat.pos_of_ne_zero em⟩
      have absurd : ∀ᵐ w ∂F.law i, False := by
        filter_upwards [vanish,(h i).2.2.1] with w wz pos
        have strict := (pos e).trans_le (single_le_sum (fun j _ => (pos j).le) (mem_univ e))
        exact strict.ne' wz
      have zl : F.law i = 0 := by simpa using absurd
      simp [zl]
  by_cases hm : 0<F.integratedCost
  · let e := (Fintype.equivFin I).symm
    let H := F.reindex e
    have clean : H.Admissible := fun j => h (e j)
    have bound := lemma_5_1 H clean ((F.reindex_cycles e).trans_le cap) ((F.reindex_cost e).symm ▸ hm)
    rw [reindex_rank,reindex_cost] at bound
    exact (div_le_iff₀ hm).mp bound
  · obtain ⟨hr,hm⟩ := none hm
    simp [hr,hm]

theorem nonnegative_profit_budgets {I : Type*} [Fintype I] (F : MetricFamily I) (h : F.Admissible)
    (cap : F.cycleMeasure ≤ volume) (pos : 0≤2*F.integratedRank-F.integratedCost) :
    F.integratedRank ≤ 2*sharpCoefficient^2 ∧ F.integratedCost ≤ 4*sharpCoefficient^2 := by
  have pack := capacity_rank_bound F h cap
  have r0 : 0 ≤ F.integratedRank := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have rank : F.integratedRank ≤ 2*sharpCoefficient^2 := by
    by_contra! bad
    nlinarith only [mul_pos (show 0<F.integratedRank by linarith [sq_nonneg sharpCoefficient]) (sub_pos.mpr bad),
      mul_nonneg (sq_nonneg sharpCoefficient) pos,pack]
  exact ⟨rank,by linarith only [rank,pos]⟩

def join {I J : Type*} (F : MetricFamily I) (G : MetricFamily J) : MetricFamily (I ⊕ J) where
  edges := Sum.elim F.edges G.edges
  vertices := Sum.elim F.vertices G.vertices
  graph | .inl i => F.graph i | .inr j => G.graph j
  law | .inl i => F.law i | .inr j => G.law j

theorem join_budgets {I J : Type*} [Fintype I] [Fintype J] (F : MetricFamily I) (G : MetricFamily J) :
    (F.join G).integratedRank = F.integratedRank+G.integratedRank ∧
    (F.join G).integratedCost = F.integratedCost+G.integratedCost ∧
    (F.join G).cycleMeasure = F.cycleMeasure+G.cycleMeasure := by
  exact ⟨Fintype.sum_sum_type ..,Fintype.sum_sum_type ..,Fintype.sum_sum_type ..⟩

end DistinctCycleLengths.MetricFamily
