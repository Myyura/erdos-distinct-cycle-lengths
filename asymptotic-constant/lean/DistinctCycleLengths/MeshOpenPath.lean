module

public import DistinctCycleLengths.MeshRootedCycle

/-! Edge-set simple paths in labelled multigraphs. Adding a distinguished
edge between the terminals closes a path to a cycle, including a digon
when the path is a single parallel edge. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset Subdivision
open scoped BigOperators Classical
noncomputable section

variable {m n : ℕ} (G : Edges m n) (u v : Fin n)

def OpenPath (s : Finset (Fin m)) : Prop :=
  ColorConnected G s ∧ degree G s u = 1 ∧ degree G s v = 1 ∧
    ∀ w, w ≠ u → w ≠ v → degree G s w = 0 ∨ degree G s w = 2

def pathSets : Finset (Finset (Fin m)) := univ.filter (OpenPath G u v)

def addClosingEdge : Edges (m+1) n := Fin.cons (u,v) G

def closePath (s : Finset (Fin m)) : Finset (Fin (m+1)) :=
  insert 0 (s.map (Fin.succEmb m))

def removeClosingEdge (s : Finset (Fin (m+1))) : Finset (Fin m) :=
  univ.filter (fun i => i.succ ∈ s)

theorem close_remove {s : Finset (Fin (m+1))} (he : 0 ∈ s) :
    closePath (removeClosingEdge s) = s := by
  ext i
  refine Fin.cases (by simpa [closePath] using he) (fun i => ?_) i
  simp [closePath,removeClosingEdge]

theorem closed_degree (s : Finset (Fin m)) (w : Fin n) :
    degree (addClosingEdge G u v) (closePath s) w =
      ((if u = w then 1 else 0) + (if v = w then 1 else 0)) + degree G s w := by
  have h : (0 : Fin (m+1)) ∉ s.map (Fin.succEmb m) := by simp
  simp [degree, closePath,sum_insert h,addClosingEdge,Fin.cons_succ]

theorem addClosingEdge_block (hg : isCyclicBlock G = true) (hne : u ≠ v) :
    isCyclicBlock (addClosingEdge G u v) = true := by
  have mono (U : Finset (Fin n)) (hc : connectedOn G univ U = true) :
      connectedOn (addClosingEdge G u v) univ U = true := by
    obtain ⟨ne,all⟩ := (cut_iff_vertex G U).mp hc
    apply (cut_iff_vertex _ U).mpr
    exact ⟨ne,fun c h => all c (fun e => h e.succ)⟩
  simp only [isCyclicBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hg ⊢
  rcases hg with ⟨-,rfl⟩|⟨nl,rest⟩
  · exact (hne (Subsingleton.elim _ _)).elim
  · right
    refine ⟨fun i => Fin.cases hne nl i,?_⟩
    rcases rest with ⟨eq,hm⟩|⟨⟨hn,c⟩,d⟩
    · exact Or.inl ⟨eq,by omega⟩
    · exact Or.inr ⟨⟨hn,mono _ c⟩,fun w => mono _ (d w)⟩

private theorem boundary_filter {s : Finset (Fin m)} (c : Fin n → Bool)
    (align : ∀ e ∈ s, c (G e).1 = c (G e).2) (b : Bool) (w : Fin n) :
    boundary G (s.filter (fun e => c (G e).1 = b)) w =
      if c w = b then boundary G s w else 0 := by
  by_cases hw : c w = b
  · simp only [hw,ite_true,boundary,degree,sum_filter]
    congr 1
    refine sum_congr rfl fun e he => ?_
    by_cases h : c (G e).1 = b
    · simp [h]
    · have n₁ : (G e).1 ≠ w := fun eq => h (eq ▸ hw)
      have n₂ : (G e).2 ≠ w := fun eq => h ((align e he).trans (eq ▸ hw))
      simp [h,n₁,n₂]
  · simp only [hw,ite_false,boundary,degree,sum_filter]
    push_cast
    apply sum_eq_zero
    intro e he
    by_cases h : c (G e).1 = b
    · have n₁ : (G e).1 ≠ w := fun eq => hw (eq ▸ h)
      have n₂ : (G e).2 ≠ w := fun eq => hw (eq ▸ (align e he).symm.trans h)
      simp [h,n₁,n₂]
    · simp [h]

theorem openPath_of_closed_cycle {s : Finset (Fin m)} (hne : u ≠ v)
    (cycle : Cycle (addClosingEdge G u v) (closePath s)) : OpenPath G u v s := by
  have du := cycle.2 u
  have dv := cycle.2 v
  rw [closed_degree] at du dv
  simp [hne,Ne.symm hne] at du dv
  have one_u : degree G s u = 1 := by omega
  have one_v : degree G s v = 1 := by omega
  have rest (w) (hu : w ≠ u) (hv : w ≠ v) : degree G s w = 0 ∨ degree G s w = 2 := by
    have hw := cycle.2 w
    simpa [closed_degree, Ne.symm hu,Ne.symm hv] using hw
  refine ⟨⟨?_,?_⟩,one_u,one_v,rest⟩
  · by_contra! hempty
    simp [hempty,degree] at one_u
  · intro c align
    have huv : c u = c v := by
      by_contra hn
      let t := s.filter (fun e => c (G e).1 = c u)
      have hw (w) (h : w ≠ u) : boundary G t w = 0 := by
        rw [show boundary G t w = _ from boundary_filter G c align (c u) w]
        by_cases hv : w = v
        · simp [hv,Ne.symm hn]
        · rcases rest w h hv with d|d <;> simp [boundary,d,show (2 : ZMod 2) = 0 by decide]
      have hu : boundary G t u = 1 := by
        rw [show boundary G t u = _ from boundary_filter G c align (c u) u]
        simp [boundary,one_u]
      have z := total_boundary G t
      rw [sum_eq_single u (fun w _ h => hw w h) (by simp), hu] at z
      exact one_ne_zero z
    have hwhole : ∀ i ∈ closePath s, c ((addClosingEdge G u v) i).1 = c ((addClosingEdge G u v) i).2 := by
      intro i
      refine Fin.cases (fun _ => huv) (fun e he => align e ?_) i
      simpa [closePath] using he
    intro e he f hf
    exact cycle.1.2 c hwhole e.succ (by simpa [closePath] using he)
      f.succ (by simpa [closePath] using hf)

/-- The original network need only be connected. Adjoining its terminal
edge must produce a cyclic block. -/
theorem augmented_block_path_count (hb : isCyclicBlock (addClosingEdge G u v) = true)
    (conn : VertexConnected G (fun _ => True) (fun _ => True)) (hne : u ≠ v) :
    (m+1-n)+1 ≤ (pathSets G u v).card := by
  let H := addClosingEdge G u v
  have incident : ∃ f : Fin m, (G f).1 = u ∨ (G f).2 = u := by
    by_contra! avoid
    have bad := conn.2 (fun z => decide (z=u))
      (fun f _ _ _ => by simp [(avoid f).1,(avoid f).2]) u trivial v trivial
    simp [Ne.symm hne] at bad
  obtain ⟨f,hf⟩ := incident
  have hzero : (H 0).1 = u ∨ (H 0).2 = u := Or.inl rfl
  obtain ⟨s,hs,pair⟩ := local_pair hb (e := 0) (f := f.succ)
    (Fin.succ_ne_zero f).symm hzero (show (H f.succ).1 = u ∨ (H f.succ).2 = u from hf)
  have hz := (pair 0 hzero).mpr (Or.inl rfl)
  obtain ⟨bound,nonempty⟩ := cycles_through_bound hb (Nat.zero_lt_of_lt u.isLt) hs hz
  let A := (cycles H).filter (fun t => (0 : Fin (m+1)) ∈ t)
  have good (t : ↥A) : removeClosingEdge t.val ∈ pathSets G u v := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,openPath_of_closed_cycle G u v hne ?_⟩
    obtain ⟨hc,he⟩ := mem_filter.mp t.property
    rw [close_remove he]
    exact (mem_cycles_iff H _).mp hc
  let code (t : ↥A) : ↥(pathSets G u v) := ⟨_,good t⟩
  have inj : Function.Injective code := by
    intro a b eq
    have same := congrArg (fun t : ↥(pathSets G u v) => closePath t.val) eq
    change closePath (removeClosingEdge a.val) = closePath (removeClosingEdge b.val) at same
    rw [close_remove (mem_filter.mp a.property).2,close_remove (mem_filter.mp b.property).2] at same
    exact Subtype.ext same
  have count := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe] at count
  have pos : 0 < A.card := card_pos.mpr nonempty
  change m+1+1-n ≤ A.card at bound
  omega

theorem cyclic_block_path_count (hg : isCyclicBlock G = true) (hne : u ≠ v) :
    (m+1-n)+1 ≤ (pathSets G u v).card :=
  augmented_block_path_count G u v (addClosingEdge_block G u v hg hne) (block_connected hg) hne

end
end DistinctCycleLengths.Mesh.EarCount
