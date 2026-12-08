module

public import DistinctCycleLengths.PackingGeometric
public import DistinctCycleLengths.EvenCircuits

/-! Private edges in two distinct circuits give independent probability constraints. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.PackingGeom
open Finset Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical

variable {m n B : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
abbrev Occ (G : Edges m n) := ↥(cycles G)

def good (G : Edges m n) (x : Sample m B) : Prop :=
  (∀ e, 3 ≤ len x e) ∧ Set.InjOn (cycleLen x) (↑(cycles G))

def hit (G : Edges m n) (x : Sample m B) (t : ℕ) :=
  ∃ s : Occ G, cycleLen x s.val = t

theorem private_edge {G : Edges m n} {s t : Occ G} (ne : s ≠ t) :
    ∃ e ∈ s.val, e ∉ t.val := by
  have c (z : Occ G) := cycle_minimal ((cycleSet_iff G z.val).mp (mem_filter.mp z.property).2)
  by_contra! hn
  rcases (c t).2.2 s.val hn (c s).2.1 with zero|same
  · exact (c s).1.ne_empty zero
  · exact ne (Subtype.ext same)

private theorem recovery {I : Type*} [DecidableEq I] {S : Finset I} {e : I} (he : e ∈ S)
    {x y : I → Fin B} (total : cycleLen x S = cycleLen y S)
    (agree : ∀ i ∈ S, i ≠ e → x i = y i) : x e = y e := by
  have rest : ∑ i ∈ S.erase e, len x i = ∑ i ∈ S.erase e, len y i :=
    sum_congr rfl (fun i hi => by simp [len,agree i (mem_erase.mp hi).2 (mem_erase.mp hi).1])
  have hx := sum_erase_add S (fun i => len x i) he
  have hy := sum_erase_add S (fun i => len y i) he
  change ∑ i ∈ S, len x i = ∑ i ∈ S, len y i at total
  unfold len at hx hy
  apply Fin.ext
  unfold len at rest total
  omega

include h0 h1 in
theorem collision {G : Edges m n} {s t : Occ G} (hn : s ≠ t) :
    mass θ (fun x : Sample m B => cycleLen x s.val = cycleLen x t.val) ≤ θ := by
  obtain ⟨e,he,ht⟩ := private_edge hn
  apply le_trans (private_coordinates h0 h1 {e} _ ?_) (by simp)
  intro x hx y hy agree
  have away (i) (h : i ≠ e) : x i = y i := agree i (by simpa using h)
  have ts : cycleLen x t.val = cycleLen y t.val :=
    sum_congr rfl (fun i hi => by simp [len,away i (fun eq => ht (eq ▸ hi))])
  funext i
  by_cases h : i=e
  · subst i; exact recovery he (hx.trans (ts.trans hy.symm)) (fun j _ => away j)
  · exact away i h

include h0 h1 in
theorem two_targets {G : Edges m n} {s t : Occ G} (hn : s ≠ t) (u v : ℕ) :
    mass θ (fun x : Sample m B => cycleLen x s.val = u ∧ cycleLen x t.val = v) ≤ θ^2 := by
  obtain ⟨e,hes,het⟩ := private_edge hn
  obtain ⟨f,hft,hfs⟩ := private_edge hn.symm
  have hef : e ≠ f := fun h => het (h ▸ hft)
  apply le_trans (private_coordinates h0 h1 {e,f} _ ?_) (by simp [hef])
  intro x hx y hy agree
  have away (i) (hi : i ≠ e) (hj : i ≠ f) : x i = y i := agree i (by simp [hi,hj])
  funext i
  by_cases h : i=e
  · subst i
    exact recovery hes (hx.1.trans hy.1.symm) (fun j hj hje => away j hje (fun eq => hfs (eq ▸ hj)))
  by_cases h' : i=f
  · subst i
    exact recovery hft (hx.2.trans hy.2.symm) (fun j hj hjf => away j (fun eq => het (eq ▸ hj)) hjf)
  exact away i h h'

include h0 h1 in
theorem short_atom (e : Fin m) (t : ℕ) :
    mass θ (fun x : Sample m B => len x e = t) ≤ θ := by
  apply le_trans (private_coordinates h0 h1 {e} _ ?_) (by simp)
  intro x hx y hy agree
  funext i
  by_cases he : i=e
  · subst i; apply Fin.ext; unfold len at hx hy; omega
  · exact agree i (by simpa using he)

include h0 h1 in
theorem short_mass :
    mass θ (fun x : Sample m B => ∃ e, len x e < 3) ≤ 2*m*θ := by
  let P (a : Fin m × Fin 2) (x : Sample m B) := len x a.1 = a.2.val+1
  have cover (x : Sample m B) (h : ∃ e, len x e < 3) : ∃ a, P a x := by
    obtain ⟨e,he⟩ := h
    unfold len at he
    exact ⟨(e,⟨(x e).val,by omega⟩),rfl⟩
  calc _ ≤ mass θ (fun x => ∃ a, P a x) := mass_mono h0 h1 cover
       _ ≤ ∑ a, mass θ (P a) := mass_union h0 h1 _
       _ ≤ ∑ _ : Fin m × Fin 2, θ := sum_le_sum (fun a _ => short_atom h0 h1 a.1 _)
       _ = _ := by simp [mul_comm]

include h0 h1 in
theorem collision_mass (G : Edges m n) :
    mass θ (fun x : Sample m B => ¬ Set.InjOn (cycleLen x) ↑(cycles G)) ≤ (cycles G).card^2*θ := by
  let P (a : Occ G × Occ G) (x : Sample m B) :=
    a.1 ≠ a.2 ∧ cycleLen x a.1.val = cycleLen x a.2.val
  have cover (x : Sample m B) (h : ¬Set.InjOn (cycleLen x) ↑(cycles G)) : ∃ a, P a x := by
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨s,hs,t,ht,eq,ne⟩ := h
    exact ⟨(⟨s,hs⟩,⟨t,ht⟩),fun h => ne (congrArg Subtype.val h),eq⟩
  have per (a : Occ G × Occ G) : mass θ (P a) ≤ θ := by
    by_cases h : a.1 = a.2
    · simpa [mass,P,h] using h0
    · exact (mass_mono h0 h1 (fun x (h : P a x) => h.2)).trans (collision h0 h1 h)
  calc _ ≤ mass θ (fun x => ∃ a, P a x) := mass_mono h0 h1 cover
       _ ≤ ∑ a, mass θ (P a) := mass_union h0 h1 _
       _ ≤ ∑ _ : Occ G × Occ G, θ := sum_le_sum (fun a _ => per a)
       _ = _ := by simp [Occ,pow_two]

include h0 h1 in
theorem codegree_mass (G : Edges m n) {u v : ℕ} (ne : u ≠ v) :
    mass θ (fun x : Sample m B => hit G x u ∧ hit G x v) ≤ (cycles G).card^2*θ^2 := by
  let P (a : Occ G × Occ G) (x : Sample m B) :=
    cycleLen x a.1.val = u ∧ cycleLen x a.2.val = v
  have cover (x : Sample m B) (h : hit G x u ∧ hit G x v) : ∃ a, P a x := by
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
    exact ⟨(s,t),hs,ht⟩
  have per (a : Occ G × Occ G) : mass θ (P a) ≤ θ^2 := by
    by_cases h : a.1 = a.2
    · have vac (x : Sample m B) : ¬P a x := fun he => ne ((h ▸ he.1).symm.trans he.2)
      simp [mass,vac,sq_nonneg]
    · exact two_targets h0 h1 h u v
  calc _ ≤ mass θ (fun x => ∃ a, P a x) := mass_mono h0 h1 cover
       _ ≤ ∑ a, mass θ (P a) := mass_union h0 h1 _
       _ ≤ ∑ _ : Occ G × Occ G, θ^2 := sum_le_sum (fun a _ => per a)
       _ = _ := by simp [Occ,pow_two,mul_assoc]

include h0 h1 in
theorem good_lower (G : Edges m n) :
    1-m*(1-θ)^B-(2*m+(cycles G).card^2)*θ ≤ mass θ (fun x : Sample m B => good G x) := by
  let _ : DecidableEq (Fin m) := Classical.decEq _
  have each (x : Sample m B) :
      weight θ x ≤ (if good G x then weight θ x else 0) +
        (if ∃ e, len x e < 3 then weight θ x else 0) +
        (if ¬Set.InjOn (cycleLen x) ↑(cycles G) then weight θ x else 0) := by
    by_cases a : ∀ e, 3 ≤ len x e <;> by_cases b : Set.InjOn (cycleLen x) ↑(cycles G) <;>
      simp [good,a,b,show (∃ e, len x e < 3) ↔ ¬∀ e, 3 ≤ len x e by simp,weight_nonneg h0 h1]
  have h := sum_le_sum (s := (univ : Finset (Sample m B))) (fun x _ => each x)
  simp only [sum_add_distrib, ← sum_filter] at h
  have ht := total_lower h0 h1 (Fin m) B
  rw [Fintype.card_fin] at ht
  have hs := short_mass (m := m) (B := B) h0 h1
  have hc := collision_mass (B := B) h0 h1 G
  unfold mass at hs hc ⊢
  simp only [sum_filter] at h hs hc ⊢
  have finish (a b c d r s t : ℝ) (ab : a ≤ b+c+d) (ra : r ≤ a) (sc : c ≤ s) (td : d ≤ t) :
      r-(s+t) ≤ b := by linarith
  rw [add_mul]
  apply finish _ _ _ _ _ _ _ h ?_ ?_ ?_
  · exact ht
  · exact hs
  · exact hc

end DistinctCycleLengths.PackingGeom
