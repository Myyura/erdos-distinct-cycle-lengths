module
public import DistinctCycleLengths.StationTreeHull

/-! A closed walk visiting every vertex while using each edge at most twice.
The insertion step crosses to a new vertex and immediately returns. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)

private theorem crossing (conn : T.Connected) (s : Finset V) (ne : s.Nonempty) (proper : s≠univ) :
    ∃ x∈s, ∃ y∉s,T.Adj x y := by
  by_contra! sealed
  have step {x y} (xy : T.Adj x y) (hx : x∈s) : y∈s := by
    by_contra no
    exact sealed x hx y no xy
  have closed {x y} (p : T.Walk x y) : x∈s → y∈s := by
    induction p with
    | nil => exact id
    | cons a _ ih => exact fun h => ih (step a h)
  obtain ⟨x,hx⟩ := ne
  apply proper
  exact eq_univ_iff_forall.mpr fun y => by obtain ⟨p⟩ := conn.preconnected x y; exact closed p hx

omit [Fintype V] in
private theorem insert_visit {r x y : V} (p : T.Walk r r) (hx : x∈p.support) (hy : y∉p.support)
    (adj : T.Adj x y) (twice : ∀ e,p.edges.count e≤2) :
    ∃ q : T.Walk r r, p.support.toFinset ⊂ q.support.toFinset ∧ ∀ e,q.edges.count e≤2 := by
  let l := p.takeUntil x hx
  let t := p.dropUntil x hx
  let q := l.append (Walk.cons adj (Walk.cons adj.symm t))
  have eq : l.append t = p := p.take_spec hx
  have before (v) (h : v∈p.support) : v∈q.support := by
    rw [← eq] at h
    rcases (Walk.mem_support_append_iff l t).mp h with h|h
    · exact (Walk.mem_support_append_iff ..).mpr (Or.inl h)
    · exact (Walk.mem_support_append_iff ..).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  have seen : y∈q.support := (Walk.mem_support_append_iff ..).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine ⟨q,Finset.ssubset_iff_subset_ne.mpr ⟨fun v h => List.mem_toFinset.mpr (before v (List.mem_toFinset.mp h)),?_⟩,?_⟩
  · intro eq
    exact hy (List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr seen))
  · intro e
    have edges : l.edges++t.edges=p.edges := by rw [← Walk.edges_append,eq]
    have tot := congrArg (List.count e) edges
    simp only [List.count_append] at tot
    have hxy : s(x,y) ∉ p.edges := fun h => hy (p.snd_mem_support_of_mem_edges h)
    have rev : s(y,x)=s(x,y) := Sym2.eq_swap
    change (l.append (Walk.cons adj (Walk.cons adj.symm t))).edges.count e ≤ 2
    simp only [Walk.edges_append,Walk.edges_cons,rev,List.count_append,List.count_cons]
    by_cases h : e=s(x,y)
    · subst e; have zero := List.count_eq_zero.mpr hxy; simp; omega
    · simp [Ne.symm h]
      have bound := twice e
      omega

theorem touring_walk (conn : T.Connected) (root : V) :
    ∃ q : T.Walk root root, (∀ v,v∈q.support) ∧ ∀ e,q.edges.count e≤2 := by
  classical
  have grow (p : T.Walk root root) (twice : ∀ e,p.edges.count e≤2) :
      ∃ q : T.Walk root root, (∀ v,v∈q.support) ∧ ∀ e,q.edges.count e≤2 := by
    generalize measure : Fintype.card V-p.support.toFinset.card=N
    induction N using Nat.strong_induction_on generalizing p with
    | h N ih =>
      by_cases full : p.support.toFinset=univ
      · exact ⟨p,fun v => List.mem_toFinset.mp (full.symm ▸ mem_univ v),twice⟩
      obtain ⟨x,hx,y,hy,adj⟩ := crossing T conn p.support.toFinset
        ⟨root,List.mem_toFinset.mpr p.start_mem_support⟩ full
      obtain ⟨q,more,bound⟩ := insert_visit T p (List.mem_toFinset.mp hx) (fun h => hy (List.mem_toFinset.mpr h)) adj twice
      have larger := card_lt_card more
      have top := card_le_univ q.support.toFinset
      exact ih _ (by omega) q bound rfl
  exact grow .nil (by simp)

end DistinctCycleLengths.Stations
