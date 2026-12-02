module
public import DistinctCycleLengths.RigidPathCount

/-! Replacing the edges of a skeleton cycle with independent choices of
terminal paths gives a genuine cycle in the expanded multigraph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset Mesh.Subdivision TwoTrees
open scoped Classical
variable {I X : Type*} {B W : I → Type*} [DecidableEq X] [DecidableEq I] [∀ i, DecidableEq (W i)]
variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))
variable (s : Finset I) (p : (i : I) → Finset (B i))

private def hit {V : Type*} [DecidableEq V] (v w : V) : ℕ := if v=w then 1 else 0
private def mass {A V : Type*} (H : A → V × V) (T : Finset A) (f : V → ℕ) :=
  ∑ e ∈ T, (f (H e).1 + f (H e).2)
private theorem mass_add {A V : Type*} (H : A → V × V) (T : Finset A) (f k : V → ℕ) :
    mass H T (fun w => f w + k w) = mass H T f + mass H T k := by
  simp [mass,Finset.sum_add_distrib]; omega
private theorem mass_mul {A V : Type*} (H : A → V × V) (T : Finset A) (f : V → ℕ) (d : ℕ) :
    mass H T (fun w => f w*d) = mass H T f*d := by
  simp [mass,add_mul,sum_mul]
private theorem mass_degree {A V : Type*} [DecidableEq V] (H : A → V × V) (T : Finset A) (x : V) :
    mass H T (fun w => hit w x) = degree H T x := rfl

private theorem degree_expand (z : X ⊕ Private W) :
    degree (expand g N) (s.sigma p) z =
    ∑ i ∈ s, mass (N i) (p i) (fun w => hit (port g i w) z) := by
  simp only [degree,mass,hit,expand,onEnds,sum_sigma]
  congr!

theorem degree_expand_vertex (paths : ∀ i ∈ s, PathSet (N i) (.inl false) (.inl true) (p i))
    (x : X) : degree (expand g N) (s.sigma p) (.inl x) = degree g s x := by
  rw [degree_expand]
  apply sum_congr rfl
  intro i hi
  have portHit (w : External (W i)) : hit (port g i w) (.inl x) =
      hit w (.inl false)*hit (g i).1 x + hit w (.inl true)*hit (g i).2 x := by
    rcases w with b|w
    · cases b <;> simp [hit,port]
    · simp [hit,port]
  simp_rw [portHit]
  rw [mass_add, mass_mul, mass_mul, mass_degree, mass_degree,
    (paths _ hi).2.1,(paths _ hi).2.2.1]
  simp [hit]

theorem degree_expand_private (i : I) (w : W i) :
    degree (expand g N) (s.sigma p) (.inr ⟨i,w⟩) =
      if i ∈ s then degree (N i) (p i) (.inr w) else 0 := by
  classical
  rw [degree_expand]
  have other (j : I) (ne : j ≠ i) : mass (N j) (p j) (fun v => hit (port g j v) (.inr ⟨i,w⟩)) = 0 := by
    have h (v : External (W j)) : hit (port g j v) (.inr ⟨i,w⟩) = 0 := by
      rcases v with b|v
      · cases b <;> simp [hit,port]
      · simp [hit,port,ne]
    simp [mass,h]
  by_cases present : i ∈ s
  · simp only [present,ite_true]
    rw [sum_eq_single i (fun j _ ne => other j ne) (by simp [present])]
    have h (v : External (W i)) : hit (port g i v) (.inr ⟨i,w⟩) = hit v (.inr w) := by
      rcases v with b|v
      · cases b <;> simp [hit,port]
      · simp [hit,port]
    simp_rw [h]
    apply mass_degree
  · simp only [present,ite_false]
    exact sum_eq_zero (fun j hj => other j (fun eq => present (eq ▸ hj)))

private theorem incident_of_degree {A V : Type*} [DecidableEq V] (H : A → V × V)
    (T : Finset A) {v : V} (h : degree H T v ≠ 0) :
    ∃ e ∈ T, (H e).1 = v ∨ (H e).2 = v := by
  by_contra! no
  exact h (sum_eq_zero (fun e he => by simp [(no e he).1,(no e he).2]))

theorem path_port_color {A V : Type*} [DecidableEq V] (H : A → V × V)
    (T : Finset A) {u v : V} (h : PathSet H u v T) (c : V → Bool)
    (aligned : ∀ e ∈ T, c (H e).1 = c (H e).2) :
    (∀ e ∈ T, c (H e).1 = c u) ∧ c u = c v := by
  have col (z : V) (hz : degree H T z = 1) : ∀ e ∈ T, c (H e).1 = c z := by
    obtain ⟨f,hf,inc⟩ := incident_of_degree H T (hz ▸ Nat.one_ne_zero)
    intro e he
    have same := h.1.2 c aligned e he f hf
    rcases inc with eq|eq
    · simpa [eq] using same
    · simpa [eq] using same.trans (aligned f hf)
  obtain ⟨f,hf⟩ := h.1.1
  exact ⟨col u h.2.1,(col u h.2.1 f hf).symm.trans (col v h.2.2.1 f hf)⟩

omit [DecidableEq X] [DecidableEq I] in
theorem expand_connected_paths (h : ColorConnected g s)
    (paths : ∀ i ∈ s, PathSet (N i) (.inl false) (.inl true) (p i)) :
    ColorConnected (expand g N) (s.sigma p) := by
    obtain ⟨i,hi⟩ := h.1
    obtain ⟨b,hb⟩ := (paths _ hi).1.1
    refine ⟨⟨⟨i,b⟩,mem_sigma.mpr ⟨hi,hb⟩⟩,?_⟩
    intro c aligns
    have portColors (j : I) (hj : j ∈ s) := path_port_color _ _ (paths j hj) (c ∘ port g j)
      (fun f hf => aligns ⟨j,f⟩ (mem_sigma.mpr ⟨hj,hf⟩))
    rintro ⟨j,b⟩ h₁ ⟨k,d⟩ h₂
    obtain ⟨sj,pj⟩ := mem_sigma.mp h₁
    obtain ⟨sk,pk⟩ := mem_sigma.mp h₂
    exact ((portColors j sj).1 b pj).trans ((h.2 (c ∘ Sum.inl) (fun t ht => (portColors t ht).2)
      j sj k sk).trans ((portColors k sk).1 d pk).symm)

theorem expand_cycle (h : Cycle g s)
    (paths : ∀ i ∈ s, PathSet (N i) (.inl false) (.inl true) (p i)) :
    Cycle (expand g N) (s.sigma p) := by
  constructor
  · exact expand_connected_paths g N s p h.1 paths
  · intro v
    rcases v with x|⟨i,w⟩
    · rw [degree_expand_vertex g N s p paths]
      exact h.2 x
    · rw [degree_expand_private]
      by_cases hi : i ∈ s
      · simp only [hi,ite_true]
        exact (paths i hi).2.2.2 _ (by simp) (by simp)
      · simp [hi]


theorem expand_path {u v : X} (h : PathSet g u v s)
    (paths : ∀ i ∈ s, PathSet (N i) (.inl false) (.inl true) (p i)) :
    PathSet (expand g N) (.inl u) (.inl v) (s.sigma p) := by
  refine ⟨expand_connected_paths g N s p h.1 paths,?_,?_,?_⟩
  · rw [degree_expand_vertex g N s p paths]; exact h.2.1
  · rw [degree_expand_vertex g N s p paths]; exact h.2.2.1
  · intro z nu nv
    rcases z with x|⟨i,w⟩
    · rw [degree_expand_vertex g N s p paths]
      exact h.2.2.2 _ (fun eq => nu (congrArg Sum.inl eq)) (fun eq => nv (congrArg Sum.inl eq))
    · rw [degree_expand_private]
      by_cases hi : i ∈ s
      · simp only [hi,ite_true]
        exact (paths i hi).2.2.2 _ (by simp) (by simp)
      · simp [hi]

end DistinctCycleLengths.RigidApex
