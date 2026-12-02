module

public import DistinctCycleLengths.TwoTreesZero

/-! Station edges determine each cycle even if arbitrary subsets of the
tree edges are contracted. -/
@[expose] public section
namespace DistinctCycleLengths.TwoTrees
open Finset
open DistinctCycleLengths.Mesh.EarCount DistinctCycleLengths.Mesh.Subdivision
open scoped BigOperators symmDiff Classical

variable {A V I : Type*} {B W : I → Type*}
variable (tree : A → V × V) (site : I → V) (station : (i : I) → B i → External (W i) × External (W i))

private theorem circ_empty {E U} (G : E → U × U) : Circulation G ∅ := by intro c; simp [moment]

private theorem circ_xor {E U : Type*} [Fintype E] [DecidableEq E] (G : E → U × U)
    {S T : Finset E} (hS : Circulation G S) (hT : Circulation G T) : Circulation G (S ∆ T) := by
  intro c
  let w (e : E) := c (G e).1 + c (G e).2
  have form (K : Finset E) : moment G K c = ∑ e, if e ∈ K then w e else 0 := by simp [moment,w]
  have eq : moment G (S ∆ T) c = moment G S c + moment G T c := by
    simp only [form, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ S <;> by_cases hf : e ∈ T <;> simp [he,hf,mem_symmDiff,ZModModule.add_self]
  rw [eq,hS c,hT c,zero_add]

private theorem moment_split (S : Finset (OutE A B)) (c : OutV V W → ZMod 2) :
    moment (collapsed tree site station) S c =
      moment tree S.toLeft (fun v => c (.inl (some v))) +
      ∑ e ∈ S.toRight, (c (outPort site e.1 (station e.1 e.2).1) + c (outPort site e.1 (station e.1 e.2).2)) := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := S)]
  simp [moment, sum_disjSum,collapsed,onEnds]

private def testPotential (x : V → ZMod 2) : OutV V W → ZMod 2
  | .inl (some v) => x v
  | .inl none => 0
  | .inr ⟨i,_⟩ => x (site i)

theorem station_determines (forest : Forest tree) {S T : Finset (OutE A B)}
    (eS : Circulation (collapsed tree site station) S) (eT : Circulation (collapsed tree site station) T)
    (eq : S.toRight = T.toRight) : S = T := by
  have left := forest S.toLeft T.toLeft (fun x => by
    have he := (eS (testPotential (W := W) site x)).trans (eT (testPotential site x)).symm
    rw [moment_split,moment_split,eq] at he
    exact add_right_cancel he)
  conv_lhs => rw [← toLeft_disjSum_toRight (u := S),left,eq,toLeft_disjSum_toRight]

variable [DecidableEq V] [DecidableEq I] [∀ i, DecidableEq (W i)]

private def hubWeight (e : Private B) :=
  (if (outPort site e.1 (station e.1 e.2).1) = .inl none then 1 else 0 : ℕ) +
  (if (outPort site e.1 (station e.1 e.2).2) = .inl none then 1 else 0 : ℕ)

private def hubDegree (S : Finset (OutE A B)) := ∑ e ∈ S.toRight, hubWeight site station e

private theorem hub_degree_eq (S : Finset (OutE A B)) :
    degree (collapsed tree site station) S (.inl none) = hubDegree site station S := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := S)]
  simp [degree,hubDegree,hubWeight,Finset.sum_disjSum,collapsed,onEnds]
  apply sum_congr rfl
  intro e _
  by_cases h₁ : outPort site e.1 (station e.1 e.2).1 = .inl none <;>
    by_cases h₂ : outPort site e.1 (station e.1 e.2).2 = .inl none <;> simp [h₁,h₂]

private theorem hub_even {S : Finset (OutE A B)} (h : Circulation (collapsed tree site station) S) :
    Even (hubDegree site station S) := by
  have eq := h (fun v => if v = .inl none then 1 else 0)
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← hub_degree_eq tree]
  simpa [moment,degree] using eq

private theorem no_tree_when_hub_unused (forest : Forest tree) {S : Finset (OutE A B)}
    (h : Circulation (collapsed tree site station) S) (zero : hubDegree site station S = 0) :
    S.toLeft = ∅ := by
  apply forest
  intro x
  have q := h (testPotential site x)
  rw [moment_split] at q
  have stationZero : (∑ e ∈ S.toRight,
      (testPotential site x (outPort site e.1 (station e.1 e.2).1) +
       testPotential site x (outPort site e.1 (station e.1 e.2).2))) = 0 := by
    apply sum_eq_zero
    intro e he
    have le := single_le_sum (f := hubWeight site station) (fun _ _ => Nat.zero_le _) he
    change hubWeight site station e ≤ hubDegree site station S at le
    rw [zero] at le
    have hh (p : External (W e.1)) (hp : outPort site e.1 p ≠ .inl none) :
        testPotential site x (outPort site e.1 p) = x (site e.1) := by
      rcases p with (_|_)|w <;> simp_all [outPort,testPotential]
    have h₁ : outPort site e.1 (station e.1 e.2).1 ≠ .inl none := by
      intro heq; simp [hubWeight,heq] at le
    have h₂ : outPort site e.1 (station e.1 e.2).2 ≠ .inl none := by
      intro heq; simp [hubWeight,heq] at le
    rw [hh _ h₁,hh _ h₂,ZModModule.add_self]
  rw [stationZero,add_zero] at q
  simpa [moment,testPotential] using q

variable [Fintype A] [Fintype V] [Fintype I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable [DecidableEq A] [∀ i,DecidableEq (B i)]

/-- A proper subset of the station edges of a cycle cannot be the
station part of any nonempty circulation. The hub has degree at most
two, so one of a proposed part and its complement misses the hub. -/
theorem station_minimal (forest : Forest tree) {S T : Finset (OutE A B)}
    (h : Circuit (collapsed tree site station) S) (ev : Circulation (collapsed tree site station) T)
    (sub : T.toRight ⊆ S.toRight) : T = ∅ ∨ T = S := by
  classical
  let R := S ∆ T
  have eR := circ_xor _ h.2.1 ev
  have rightR : R.toRight = S.toRight \ T.toRight := by
    ext e
    have inc : Sum.inr e ∈ T → Sum.inr e ∈ S := fun t => mem_toRight.mp (sub (mem_toRight.mpr t))
    simp [R,mem_symmDiff]; tauto
  have total : hubDegree site station R + hubDegree site station T = hubDegree site station S := by
    simp only [hubDegree,rightR,sum_sdiff sub]
  obtain ⟨a,ha⟩ := hub_even tree site station ev
  obtain ⟨b,hb⟩ := hub_even tree site station eR
  have cap := ((abstract_circuit_iff ..).mp h).2 (.inl none)
  rw [hub_degree_eq] at cap
  have zero_or : hubDegree site station T = 0 ∨ hubDegree site station R = 0 := by
    change hubDegree site station R = b+b at hb
    omega
  have part {U : Finset (OutE A B)} (even : Circulation (collapsed tree site station) U)
      (inc : U.toRight ⊆ S.toRight) (z : hubDegree site station U = 0) : U = ∅ ∨ U = S := by
    apply h.2.2 _ _ even
    have tr := no_tree_when_hub_unused tree site station forest even z
    conv_lhs => rw [← toLeft_disjSum_toRight (u := U),tr]
    exact disjSum_subset.mpr ⟨empty_subset _,inc⟩
  rcases zero_or with z|z
  · exact part ev sub z
  · obtain emp|all := part eR (rightR ▸ sdiff_subset ..) z
    · exact Or.inr (symmDiff_eq_empty.mp emp).symm
    · left
      ext e
      have q := Finset.ext_iff.mp all e
      simp only [mem_symmDiff,notMem_empty,iff_false] at q ⊢
      tauto

def treeZero (Z : Finset A) : Finset (OutE A B) := Z.disjSum ∅

omit [DecidableEq V] [∀ i, DecidableEq (W i)] [Fintype A] [Fintype V] [Fintype I]
    [∀ i, Fintype (B i)] [∀ i, Fintype (W i)] in
private theorem trim_station (S : Finset (OutE A B)) (Z : Finset A) :
    (S \ treeZero Z).toRight = S.toRight := by ext e; simp [treeZero]

theorem trim_circuit (forest : Forest tree) {S : Finset (OutE A B)}
    (h : Circuit (collapsed tree site station) S) (Z : Finset A) :
    Circuit (shrink (collapsed tree site station) (treeZero Z)) (S \ treeZero Z) := by
  classical
  refine ⟨?_, drop_after_shrink _ _ _ h.2.1, ?_⟩
  · by_contra! empty
    have rhs := congrArg Finset.toRight empty
    rw [trim_station] at rhs
    exact h.1.ne_empty (station_determines tree site station forest h.2.1 (circ_empty _) rhs)
  · intro B₀ sub even
    have dis : Disjoint B₀ (treeZero Z) := disjoint_left.mpr (fun _ hb => (mem_sdiff.mp (sub hb)).2)
    obtain ⟨R,eq,eR⟩ := lift_after_shrink _ _ _ dis even
    have sub' := toRight_subset_toRight (eq ▸ sub)
    simp only [trim_station] at sub'
    rcases station_minimal tree site station forest h eR sub' with emp|all
    · left; simpa [emp] using eq.symm
    · right; simpa [all] using eq.symm

omit [DecidableEq V] [∀ i, DecidableEq (W i)] [Fintype A] [Fintype V] [Fintype I]
    [∀ i, Fintype (B i)] [∀ i, Fintype (W i)] in
theorem untrim_circuit (forest : Forest tree) {S : Finset (OutE A B)} {Z : Finset A}
    (dis : Disjoint S (treeZero Z)) (h : Circuit (shrink (collapsed tree site station) (treeZero Z)) S) :
    ∃ R, R \ treeZero Z = S ∧ Circuit (collapsed tree site station) R := by
  classical
  obtain ⟨R,eq,eR⟩ := lift_after_shrink _ _ _ dis h.2.1
  refine ⟨R,eq,?_,eR,?_⟩
  · by_contra! em; exact h.1.ne_empty (by simpa [em] using eq.symm)
  · intro B₀ sub ev
    have sub' : B₀ \ treeZero Z ⊆ S := eq ▸ Finset.sdiff_subset_sdiff sub (Subset.rfl)
    rcases h.2.2 _ sub' (drop_after_shrink _ _ _ ev) with em|full
    · left
      apply station_determines tree site station forest ev (circ_empty _)
      simpa only [trim_station] using congrArg Finset.toRight em
    · right
      apply station_determines tree site station forest ev eR
      simpa only [trim_station] using congrArg Finset.toRight (full.trans eq.symm)

omit [Fintype A] [Fintype I] [∀ i,Fintype (B i)] in
private theorem trim_length (l r : A → ℝ) (cost : Private B → ℝ) (Z : Finset A)
    (hz : ∀ e ∈ Z, l e + r e = 0) (S : Finset (OutE A B)) :
    ∑ e ∈ S \ treeZero Z, outLength l r cost e = ∑ e ∈ S, outLength l r cost e := by
  apply Finset.sum_subset (sdiff_subset ..)
  rintro (e|e) he hn <;> simp [treeZero,he,outLength] at hn ⊢
  exact hz _ hn

/-- Any three independently chosen subsets of zero-length tree edges may
be contracted. The injection is on the actual quotient graphs, with their
removed edge labels excluded. -/
theorem independent_contractions (forest : Forest tree) (l r : A → ℝ) (cost : Private B → ℝ)
    (L R Z : Finset A) (zl : ∀ e ∈ L, l e = 0) (zr : ∀ e ∈ R, r e = 0)
    (zz : ∀ e ∈ Z, l e + r e = 0) :
    ∃ f : {S : Finset (OutE A B) // Disjoint S (treeZero Z) ∧
        Cycle (shrink (collapsed tree site station) (treeZero Z)) S} →
      {Q : Finset (InE A B) // Disjoint Q (inZero L R) ∧
        Cycle (shrink (original tree site station) (inZero L R)) Q},
      Function.Injective f ∧ ∀ S, ∑ e ∈ (f S).val, inLength l r cost e =
        ∑ e ∈ S.val, outLength l r cost e := by
  classical
  let := componentFintype (fun e : ↥(treeZero Z) => collapsed tree site station e.val)
  let := componentFintype (fun e : ↥(inZero L R) => original tree site station e.val)
  let Dom := {S : Finset (OutE A B) // Disjoint S (treeZero Z) ∧
    Cycle (shrink (collapsed tree site station) (treeZero Z)) S}
  have liftable (S : Dom) := untrim_circuit tree site station forest S.property.1
    ((abstract_circuit_iff ..).mpr S.property.2)
  choose full cut real using liftable
  let F (S : Dom) := keepLift L R (full S)
  have ok (S : Dom) : Circuit (shrink (original tree site station) (inZero L R)) (F S) := by
    have trimmed := trim_circuit tree site station forest (real S) (L ∩ R)
    change Circuit (shrink (collapsed tree site station) (outZero L R)) (full S \ outZero L R) at trimmed
    have hdis : Disjoint (full S \ outZero L R) (outZero L R) := disjoint_left.mpr
      (fun _ he => (mem_sdiff.mp he).2)
    have q := keep_circuit tree site station forest L R _ hdis trimmed
    have heq : keepLift L R (full S \ outZero L R) = F S := by
      ext ((e|e)|b) <;> simp [F,keepLift,lifted,inZero,outZero] <;> tauto
    rwa [heq] at q
  let f (S : Dom) : {Q : Finset (InE A B) // Disjoint Q (inZero L R) ∧
        Cycle (shrink (original tree site station) (inZero L R)) Q} :=
    ⟨F S,disjoint_left.mpr (fun _ he => (mem_sdiff.mp he).2),(abstract_circuit_iff ..).mp (ok S)⟩
  refine ⟨f,?_,?_⟩
  · intro S T same
    have eql : (F S).toRight = (F T).toRight := congrArg (fun x => x.val.toRight) same
    have rhs (U : Dom) : (F U).toRight = (full U).toRight := by
      ext b; simp [F,keepLift,lifted,inZero]
    have eq := station_determines tree site station forest (real S).2.1 (real T).2.1
      ((rhs S).symm.trans (eql.trans (rhs T)))
    exact Subtype.ext ((cut S).symm.trans ((congrArg (fun X => X \ treeZero Z) eq).trans (cut T)))
  · intro S
    change ∑ e ∈ keepLift L R (full S), _ = _
    rw [ keep_length l r cost L R zl zr, ← cut S, trim_length l r cost Z zz]

/-- Paper Lemma 4.5. The tree has a root, a single component, no binary
cycles, and one more vertex than edges. The graph data permit any finite
family of private two-terminal stations, including an empty family and
repeated attachment vertices. The first two conclusions compare the
uncontracted graphs. In the cycle conclusion the three sets of zero
edges may be chosen independently; taking all three empty gives the
ordinary lift. The separate map `lifted` implements that lift directly.
The proofs also work for signed lengths whenever all contracted edges
have length zero. -/
theorem two_tree_transfer
    (forest : Forest tree) (root : V)
    (conn : ∀ v w, (Quot.mk _ v : Components tree) = Quot.mk _ w)
    (size : Fintype.card V = Fintype.card A + 1) (l r : A → ℝ) (cost : Private B → ℝ) :
    (∑ e, inLength l r cost e = ∑ e, outLength l r cost e) ∧
    (Fintype.card (InE A B) + Nat.card (Components (original tree site station)) - Fintype.card (InV V W) =
      Fintype.card (OutE A B) + Nat.card (Components (collapsed tree site station)) - Fintype.card (OutV V W)) ∧
    ∀ (L R Z : Finset A), (∀ e ∈ L, l e = 0) → (∀ e ∈ R, r e = 0) →
      (∀ e ∈ Z, l e + r e = 0) →
      ∃ f : {S : Finset (OutE A B) // Disjoint S (treeZero Z) ∧
        Cycle (shrink (collapsed tree site station) (treeZero Z)) S} →
        {Q : Finset (InE A B) // Disjoint Q (inZero L R) ∧
          Cycle (shrink (original tree site station) (inZero L R)) Q},
        Function.Injective f ∧ ∀ S, ∑ e ∈ (f S).val, inLength l r cost e =
          ∑ e ∈ S.val, outLength l r cost e :=
  ⟨total_length l r cost,rank_eq tree site station root conn size,
    fun L R Z => independent_contractions tree site station forest l r cost L R Z⟩

end DistinctCycleLengths.TwoTrees
