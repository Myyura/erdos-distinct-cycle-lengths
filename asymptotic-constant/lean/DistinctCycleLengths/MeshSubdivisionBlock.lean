module

public import DistinctCycleLengths.MeshRelabel
public import DistinctCycleLengths.MeshSubdivisionRows

/-! Connectivity of subdivided cyclic blocks after deleting any one vertex. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Subdivision
open Finset

variable {E V : Type*}

/-- Connectivity on a specified vertex set, possibly deleting some edges. -/
def VertexConnected (G : E → V × V) (good : V → Prop) (enabled : E → Prop) : Prop :=
  (∃ v, good v) ∧ ∀ c : V → Bool,
    (∀ e, enabled e → good (G e).1 → good (G e).2 → c (G e).1 = c (G e).2) →
    ∀ v, good v → ∀ w, good w → c v = c w

private def point (G : E → V × V) (d : E → ℕ) (e : E) (i : ℕ) : Node V d :=
  if h : i = 0 then .inl (G e).1 else if h' : i ≤ d e then
    .inr ⟨e,⟨i-1,by omega⟩⟩ else .inl (G e).2

@[simp] private theorem point_zero (G : E → V × V) (d) (e) :
    point G d e 0 = .inl (G e).1 := by simp [point]

@[simp] private theorem point_last (G : E → V × V) (d) (e) :
    point G d e (d e+1) = .inl (G e).2 := by simp [point]

@[simp] private theorem point_inside (G : E → V × V) (d) (e) (j : Fin (d e)) :
    point G d e (j.val+1) = .inr ⟨e,j⟩ := by simp [point, j.isLt]

private theorem left_point (G : E → V × V) (d) (e) (i : Fin (d e+1)) :
    (segments G d ⟨e,i⟩).1 = point G d e i.val := by
  cases i using Fin.cases <;> simp [segments]

private theorem right_point (G : E → V × V) (d) (e) (i : Fin (d e+1)) :
    (segments G d ⟨e,i⟩).2 = point G d e (i.val+1) := by
  cases i using Fin.lastCases <;> simp [segments]

private theorem index_cases {D i : ℕ} (hi : i ≤ D+1) :
    i = 0 ∨ i = D+1 ∨ ∃ j : Fin D, i = j.val+1 := by
  by_cases h₀ : i = 0
  · exact Or.inl h₀
  by_cases h₁ : i = D+1
  · exact Or.inr (Or.inl h₁)
  exact Or.inr (Or.inr ⟨⟨i-1,by omega⟩,by simp; omega⟩)

private theorem point_injective (G : E → V × V) (d) (e) (hloop : (G e).1 ≠ (G e).2)
    {i j : ℕ} (hi : i ≤ d e+1) (hj : j ≤ d e+1) (h : point G d e i = point G d e j) : i = j := by
  rcases index_cases hi with rfl|rfl|⟨a,rfl⟩ <;> rcases index_cases hj with rfl|rfl|⟨b,rfl⟩ <;>
    simp_all [Ne.symm hloop]

private theorem inner_injective (G : E → V × V) (d) (e) (x : (f:E) × Fin (d f))
    {i j : ℕ} (hi : i ≤ d e+1) (hj : j ≤ d e+1)
    (h : point G d e i = .inr x) (h' : point G d e j = .inr x) : i = j := by
  rcases index_cases hi with rfl|rfl|⟨a,rfl⟩ <;>
    rcases index_cases hj with rfl|rfl|⟨b,rfl⟩ <;>
    simp_all
  exact congrArg (fun y : (f:E) × Fin (d f) => y.2.val) (h.trans h'.symm)

private theorem colour_interval (G : E → V × V) (d) (good : Node V d → Prop) (c : Node V d → Bool)
    (align : ∀ s, good (segments G d s).1 → good (segments G d s).2 →
      c (segments G d s).1 = c (segments G d s).2) (e : E) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ d e+1)
    (clear : ∀ k, i ≤ k → k ≤ j → good (point G d e k)) :
    c (point G d e i) = c (point G d e j) := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; rfl
  | succ j ih =>
    by_cases hi : i = j+1
    · subst i; rfl
    · have hclear := ih (by omega) (by omega) (fun k hk hk' => clear k hk (by omega))
      have step := align ⟨e,⟨j,by omega⟩⟩
      rw [left_point,right_point] at step
      exact hclear.trans (step (clear j (by omega) (by omega)) (clear (j+1) hij (by omega)))

private theorem extend_connectivity (G : E → V × V) (d) (good : Node V d → Prop) (enabled : E → Prop)
    (old : VertexConnected G (fun v => good (.inl v)) enabled)
    (whole : ∀ e, enabled e → good (.inl (G e).1) → good (.inl (G e).2) →
      ∀ i ≤ d e+1, good (point G d e i))
    (single : ∀ e i j, i ≤ d e+1 → j ≤ d e+1 →
      ¬good (point G d e i) → ¬good (point G d e j) → i = j) :
    VertexConnected (segments G d) good (fun _ => True) := by
  classical
  obtain ⟨⟨base,hb⟩, oldColours⟩ := old
  refine ⟨⟨.inl base,hb⟩,?_⟩
  intro c align
  have run := colour_interval G d good c (fun s => align s trivial)
  have orig := oldColours (fun v => c (.inl v)) (fun e he hu hv => by
    simpa using run e (i := 0) (j := d e+1) (by omega) (by omega) (fun i _ hi => whole e he hu hv i hi))
  have mono (v : Node V d) (hv : good v) : c v = c (.inl base) := by
    rcases v with v|⟨e,j⟩
    · exact orig v hv base hb
    · have hj : good (point G d e (j.val+1)) := by simpa using hv
      by_cases headClear : ∀ k ≤ j.val+1, good (point G d e k)
      · have hstart : good (.inl (G e).1) := by simpa using headClear 0 (by omega)
        have step := run e (i := 0) (j := j.val+1) (by omega) (by omega) (fun k _ hk => headClear k hk)
        exact (by simpa using step.symm.trans (by simpa using orig _ hstart base hb))
      · push Not at headClear
        obtain ⟨k,hk,hbad⟩ := headClear
        have path (l) (hl : j.val+1 ≤ l) (hl' : l ≤ d e+1) : good (point G d e l) := by
          by_contra h
          have eq := single e k l (by omega) hl' hbad h
          have : k = j.val+1 := by omega
          exact (this ▸ hbad) hj
        have hend : good (.inl (G e).2) := by simpa using path (d e+1) (by omega) (by omega)
        have step := run e (i := j.val+1) (j := d e+1) (by omega) (by omega) path
        exact (by simpa using step.trans (by simpa using orig _ hend base hb))
  exact fun v hv w hw => (mono v hv).trans (mono w hw).symm

theorem full_subdivision (G : E → V × V) (d) (h : VertexConnected G (fun _ => True) (fun _ => True)) :
    VertexConnected (segments G d) (fun _ => True) (fun _ => True) :=
  extend_connectivity G d _ _ h (by simp) (by simp)

theorem delete_original (G : E → V × V) (d) (v : V) (loopless : ∀ e, (G e).1 ≠ (G e).2)
    (h : VertexConnected G (· ≠ v) (fun _ => True)) :
    VertexConnected (segments G d) (· ≠ .inl v) (fun _ => True) := by
  apply extend_connectivity G d _ (fun _ => True)
  · simpa using h
  · intro e _ hu hv i hi
    rcases index_cases hi with rfl|rfl|⟨j,rfl⟩ <;> simp_all
  · intro e i j hi hj h₁ h₂
    simp only [not_not] at h₁ h₂
    exact point_injective G d e (loopless e) hi hj (h₁.trans h₂.symm)

theorem delete_internal (G : E → V × V) (d) (v : (f:E) × Fin (d f))
    (h : VertexConnected G (fun _ => True) (· ≠ v.1)) :
    VertexConnected (segments G d) (· ≠ .inr v) (fun _ => True) := by
  apply extend_connectivity G d _ (· ≠ v.1)
  · simpa using h
  · intro e he _ _ i hi
    rcases index_cases hi with rfl|rfl|⟨j,rfl⟩ <;> simp
    rintro h
    exact he (congrArg Sigma.fst h)
  · intro e i j hi hj h₁ h₂
    simp only [not_not] at h₁ h₂
    exact inner_injective G d e v hi hj h₁ h₂

/-- In a graph with a third vertex distinct from the ends of an edge,
vertex-deletion connectivity forces connectivity after deleting that edge. -/
theorem delete_edge (G : E → V × V) (e : E) (full : VertexConnected G (fun _ => True) (fun _ => True))
    (del : ∀ v, VertexConnected G (· ≠ v) (fun _ => True))
    (third : ∃ v, v ≠ (G e).1 ∧ v ≠ (G e).2) :
    VertexConnected G (fun _ => True) (· ≠ e) := by
  refine ⟨full.1,?_⟩
  intro c hc
  apply full.2 c
  intro f _ _ _
  by_cases eq : f = e
  · subst f
    by_cases same : (G e).1 = (G e).2
    · rw [same]
    obtain ⟨v,h₁,h₂⟩ := third
    have aligned (w : V) (hw : w = (G e).1 ∨ w = (G e).2) :
        ∀ f, True → (G f).1 ≠ w → (G f).2 ≠ w → c (G f).1 = c (G f).2 := by
      intro f _ ha hb
      exact hc f (by rintro rfl; rcases hw with rfl|rfl <;> contradiction) trivial trivial
    exact ((del _).2 c (aligned _ (Or.inr rfl)) _ same _ h₂).trans
      ((del _).2 c (aligned _ (Or.inl rfl)) _ h₁ _ (Ne.symm same))
  · exact hc f eq trivial trivial

theorem cut_iff_vertex {m n : ℕ} (G : Edges m n) (U : Finset (Fin n)) :
    connectedOn G univ U = true ↔ VertexConnected G (· ∈ U) (fun _ => True) := by
  classical
  rw [connectedOn, decide_eq_true_eq]
  constructor
  · rintro ⟨ne,cuts⟩
    refine ⟨ne,?_⟩
    intro c a v hv w hw
    by_contra hn
    let A := univ.filter (fun z => c z = c v)
    have inside : (U ∩ A).Nonempty := ⟨v, by simp [hv,A]⟩
    have outside : (U \ A).Nonempty := ⟨w, by simp [hw,A,Ne.symm hn]⟩
    obtain ⟨e,_,h₁,h₂,hcross⟩ := cuts A inside outside
    simp [A,a e trivial h₁ h₂] at hcross
  · rintro ⟨ne,mono⟩
    refine ⟨ne,?_⟩
    intro A h₁ h₂
    by_contra hn
    have aligned (e) (_ : True) (hp : (G e).1 ∈ U) (hq : (G e).2 ∈ U) :
        decide ((G e).1 ∈ A) = decide ((G e).2 ∈ A) := by
      by_contra h
      exact hn ⟨e,mem_univ e,hp,hq, by
        by_cases h₁ : (G e).1 ∈ A <;> by_cases h₂ : (G e).2 ∈ A <;> simp_all⟩
    obtain ⟨v,hv⟩ := h₁
    obtain ⟨w,hw⟩ := h₂
    obtain ⟨hvU,hvA⟩ := mem_inter.mp hv
    obtain ⟨hwU,hwA⟩ := mem_sdiff.mp hw
    have eq := mono (fun z => decide (z ∈ A)) aligned v hvU w hwU
    simp [hvA,hwA] at eq

theorem cut_relabel {m n : ℕ} (i : E ≃ Fin m) (j : V ≃ Fin n) (G : E → V × V)
    (U : Finset (Fin n)) :
    connectedOn (labelled i j G) univ U = true ↔
      VertexConnected G (fun v => j v ∈ U) (fun _ => True) := by
  rw [cut_iff_vertex]
  constructor
  · rintro ⟨⟨v,hv⟩,h⟩
    refine ⟨⟨j.symm v,by simpa using hv⟩,?_⟩
    intro c a u hu v hv
    have q := h (fun v => c (j.symm v)) (fun e _ h₁ h₂ => by
      obtain ⟨e,rfl⟩ := i.surjective e
      simpa using a e trivial (by simpa using h₁) (by simpa using h₂))
    simpa using q _ hu _ hv
  · rintro ⟨⟨v,hv⟩,h⟩
    refine ⟨⟨j v,hv⟩,?_⟩
    intro c a u hu v hv
    obtain ⟨u,rfl⟩ := j.surjective u
    obtain ⟨v,rfl⟩ := j.surjective v
    exact h (fun v => c (j v)) (fun e _ h₁ h₂ => by
      simpa using a (i e) trivial (by simpa using h₁) (by simpa using h₂)) u hu v hv

private theorem loopless_subdivision (G : E → V × V) (d : E → ℕ) (nonloop : ∀ e, (G e).1 ≠ (G e).2) :
    ∀ s, (segments G d s).1 ≠ (segments G d s).2 := by
  rintro ⟨e,i⟩ h
  rw [left_point,right_point] at h
  have := point_injective G d e (nonloop e) (by omega) (by omega) h
  omega

private theorem assemble {m n} (G : Edges m n) (d : Fin m → ℕ)
    (nonloop : ∀ s, (segments G d s).1 ≠ (segments G d s).2)
    (edges : Fintype.card (Node (Fin n) d) = 2 → 2 ≤ Fintype.card (Seg d)) (vertices : 2 ≤ Fintype.card (Node (Fin n) d))
    (full : VertexConnected (segments G d) (fun _ => True) (fun _ => True))
    (del : ∀ v, VertexConnected (segments G d) (· ≠ v) (fun _ => True)) :
    isCyclicBlock (unitGraph G d) = true := by
  classical
  let i := Fintype.equivFin (Seg d)
  let j := Fintype.equivFin (Node (Fin n) d)
  simp only [isCyclicBlock, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  right
  constructor
  · intro f hh
    obtain ⟨s,rfl⟩ := i.surjective f
    change (labelled i j (segments G d) (i s)).1 = (labelled i j (segments G d) (i s)).2 at hh
    rw [labelled_apply] at hh
    exact nonloop s (j.injective hh)
  · by_cases small : Fintype.card (Node (Fin n) d) = 2
    · exact Or.inl ⟨small,edges small⟩
    right
    refine ⟨⟨by omega,?_⟩,?_⟩
    · exact (cut_relabel i j (segments G d) univ).mpr (by simpa using full)
    · intro v
      obtain ⟨v,rfl⟩ := j.surjective v
      exact (cut_relabel i j (segments G d) (univ.erase (j v))).mpr (by simpa using del v)

private theorem regular_subdivision {m n} (G : Edges m n) (d : Fin m → ℕ)
    (nonloop : ∀ s, (G s).1 ≠ (G s).2)
    (edges : n = 2 → 2 ≤ m) (vertices : 2 ≤ n)
    (full : VertexConnected G (fun _ => True) (fun _ => True))
    (del : ∀ v, VertexConnected G (· ≠ v) (fun _ => True))
    (noBridges : ∀ e, VertexConnected G (fun _ => True) (· ≠ e)) :
    isCyclicBlock (unitGraph G d) = true := by
  classical
  refine assemble G d (loopless_subdivision G d nonloop) ?_ ?_ (full_subdivision G d full) ?_
  · intro small
    rw [full_vertex_count] at small
    have := edges (by omega)
    rw [full_edge_count,Finset.sum_add_distrib]; simp; omega
  · rw [full_vertex_count]; omega
  · rintro (v|v)
    · exact delete_original G d v nonloop (del v)
    · exact delete_internal G d v (noBridges v.1)

private theorem third_vertex {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
  let A : Finset (Fin n) := {u,v}
  have hA : A.card ≤ 2 := Finset.card_le_two
  obtain ⟨w,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := A) (t := univ)
    (by simp; omega)
  exact ⟨w,by simpa [A] using hw.2⟩

private theorem parallel_connections {m : ℕ} (G : Edges m 2)
    (nonloop : ∀ e, (G e).1 ≠ (G e).2) (enabled : Fin m → Prop)
    (hne : ∃ e, enabled e) : VertexConnected G (fun _ => True) enabled := by
  refine ⟨⟨0,trivial⟩,?_⟩
  intro c a u _ v _
  obtain ⟨e,he⟩ := hne
  have h := a e he trivial trivial
  have hn := nonloop e
  generalize hl : (G e).1 = l at h hn
  generalize hr : (G e).2 = r at h hn
  fin_cases l <;> fin_cases r <;> fin_cases u <;> fin_cases v <;> simp_all

private theorem parallel_delete {m : ℕ} (G : Edges m 2) (v : Fin 2) :
    VertexConnected G (· ≠ v) (fun _ => True) := by
  refine ⟨⟨1-v,by fin_cases v <;> decide⟩,?_⟩
  intro c _ u hu w hw
  fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all

private theorem subdivided_edges_no_loops (G : E → V × V) (d : E → ℕ) (extra : ∀ e, 0 < d e) :
    ∀ s, (segments G d s).1 ≠ (segments G d s).2 := by
  rintro ⟨e,i⟩ h
  rw [left_point,right_point] at h
  by_cases h₀ : i.val = 0
  · have h₁ : 1 ≤ d e := extra e
    simp [point,h₀,h₁] at h
  have hi : i.val ≤ d e := by omega
  simp only [point, dite_eq_right h₀, dite_eq_left hi, Nat.succ_ne_zero, dite_false] at h
  split at h
  · have h' := congrArg (fun s : (f:E) × Fin (d f) => s.2.val) (Sum.inr.inj h)
    dsimp at h'
    omega
  · contradiction

private theorem delete_loop_vertex (G : Edges 1 1) (d : Fin 1 → ℕ) (v : Fin 1)
    (hd : 0 < d 0) :
    VertexConnected (segments G d) (· ≠ .inl v) (fun _ => True) := by
  refine ⟨⟨.inr ⟨0,⟨0,hd⟩⟩, by simp⟩, ?_⟩
  intro c a u hu w hw
  have at_base (z : Node (Fin 1) d) (hz : z ≠ .inl v) :
      c z = c (.inr ⟨0,⟨0,hd⟩⟩) := by
    rcases z with v'|⟨e,j⟩
    · exact (hz (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · obtain rfl : e = 0 := Subsingleton.elim _ _
      have step := colour_interval G d (· ≠ .inl v) c (fun s => a s trivial) 0
        (i := 1) (j := j.val+1) (by omega) (by omega) (fun k hk hk' => by
          have eq : point G d 0 k = .inr ⟨0,⟨k-1,by omega⟩⟩ := by
            simp [point,show k ≠ 0 by omega,show k ≤ d 0 by omega]
          simp [eq])
      have h₁ := point_inside G d 0 (⟨0,hd⟩ : Fin (d 0))
      change point G d 0 1 = _ at h₁
      simpa only [point_inside,h₁] using step.symm
  exact (at_base u hu).trans (at_base w hw).symm

private theorem loop_subdivision (G : Edges 1 1) (d : Fin 1 → ℕ) :
    isCyclicBlock (unitGraph G d) = true := by
  classical
  have szE : Fintype.card (Seg d) = d 0 + 1 := by simp
  have szV : Fintype.card (Node (Fin 1) d) = d 0 + 1 := by simp [Nat.add_comm]
  by_cases zero : d 0 = 0
  · simp [isCyclicBlock,szE,szV,zero]
  have hp : 0 < d 0 := by omega
  have singleton (enabled : Fin 1 → Prop) : VertexConnected G (fun _ => True) enabled :=
    ⟨⟨0,trivial⟩,fun c _ v _ w _ => congrArg c (Subsingleton.elim v w)⟩
  refine assemble G d (subdivided_edges_no_loops G d (fun e => by simpa [Subsingleton.elim e 0] using hp))
    (by omega) (by omega) (full_subdivision G d (singleton _)) ?_
  rintro (v|v)
  · exact delete_loop_vertex G d v hp
  · exact delete_internal G d v (singleton _)

/-- Subdividing each edge of a cyclic block into any positive number of
segments preserves its cyclic-block status in the labelled catalogue. -/
theorem unitGraph_isCyclicBlock {m n} (G : Edges m n) (d : Fin m → ℕ) (h : isCyclicBlock G = true) :
    isCyclicBlock (unitGraph G d) = true := by
  classical
  simp only [isCyclicBlock,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨loopless,h⟩
  · exact loop_subdivision G d
  rcases h with ⟨rfl,hm⟩ | ⟨⟨hn,full⟩,del⟩
  · apply regular_subdivision G d loopless (fun _ => hm) (by omega)
    · exact parallel_connections G loopless _ ⟨⟨0,by omega⟩,trivial⟩
    · exact parallel_delete G
    · intro e
      apply parallel_connections G loopless
      by_cases he : e.val = 0
      · exact ⟨⟨1,by omega⟩,by rintro h; have := congrArg Fin.val h; simp_all⟩
      · exact ⟨⟨0,by omega⟩,by rintro h; have := congrArg Fin.val h; simp_all⟩
  · have cf : VertexConnected G (fun _ => True) (fun _ => True) := by
      simpa using (cut_iff_vertex ..).mp full
    have cd (v : Fin n) : VertexConnected G (· ≠ v) (fun _ => True) := by
      simpa using (cut_iff_vertex ..).mp (del v)
    exact regular_subdivision G d loopless (by omega) (by omega) cf cd
      (fun e => delete_edge G e cf cd (third_vertex hn _ _))

end DistinctCycleLengths.Mesh.Subdivision
