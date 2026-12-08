module
public import DistinctCycleLengths.V2KernelWheelSource
public import DistinctCycleLengths.V2KernelCharacterLoads

/-! Characters of a wheel are determined by their values on the rim triangles. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Wheel
open Finset Mesh Mesh.EarCount Mesh.Subdivision
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem coord_linear {E V : Type} [DecidableEq E] (g : E → V × V) (e : E) :
    Character g (fun S => chi S e) := by
  intro S T _ _
  have two : (1:ZMod 2)+1=0 := by decide
  by_cases a : e∈S <;> by_cases b : e∈T <;> simp [chi,mem_symmDiff,a,b,two]

private theorem xor_circulation {E V : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {S T : Finset E} (es : Circulation g S) (et : Circulation g T) :
    Circulation g (S ∆ T) := by
  intro f
  have mask (R : Finset E) : moment g R f =
      ∑ e, chi R e*(f (g e).1+f (g e).2) := by
    unfold moment
    simp only [chi,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [mask,coord_linear g _ S T es et,add_mul,sum_add_distrib]
  rw [←mask,←mask,es f,et f,zero_add]

variable {n : ℕ} [NeZero n]
abbrev RimEdges (n : ℕ) := ZMod n ⊕ ZMod n

def blade (hw : 1<n) (a : ZMod n) := arc (k:=1) hw a

omit [NeZero n] in
private theorem blade_edges (hw : 1<n) (a : ZMod n) :
    blade hw a = ({a}:Finset (ZMod n)).disjSum {a,a+1} := by
  have one : interval 1 hw a = {a} := by
    ext k
    rw [interval_mem]
    simp [eq_comm]
  simp [blade,arc,one]

omit [NeZero n] in
private theorem no_rim {T : Finset (RimEdges n)} (ev : Circulation (graph n) T)
    (empty : T.toLeft = ∅) : T = ∅ := by
  have rt := T.toLeft_disjSum_toRight
  rw [empty] at rt
  have none : T.toRight = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have deg := ev (fun x => if x=some a then 1 else 0)
    conv at deg => lhs; rw [←rt]
    simp [moment,graph,ha] at deg
  rw [←rt,none]
  simp

/-- Agreement on all the elementary rim triangles implies agreement
on every even set, including unions of edge-disjoint cycles. -/
theorem character_ext_blades (hw : 1<n) {χ η : Finset (RimEdges n) → ZMod 2}
    (lc : Character (graph n) χ) (le : Character (graph n) η)
    (same : ∀ a,χ (blade hw a)=η (blade hw a))
    (T : Finset (RimEdges n)) (ev : Circulation (graph n) T) : χ T=η T := by
  suffices ∀ A : Finset (ZMod n), ∀ T, Circulation (graph n) T → T.toLeft=A → χ T=η T by
    exact this T.toLeft T ev rfl
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro T et rim
    by_cases emp : A=∅
    · subst A
      obtain rfl := no_rim et emp
      have ez : Circulation (graph n) ∅ := by simp [Circulation,moment]
      have cz := lc ∅ ∅ ez ez
      have dz := le ∅ ∅ ez ez
      simp only [symmDiff_self] at cz dz
      have ca : χ ∅=0 := by simpa using (add_left_cancel (a:=χ ∅) (show χ ∅+0=χ ∅+χ ∅ by simpa using cz)).symm
      have da : η ∅=0 := by simpa using (add_left_cancel (a:=η ∅) (show η ∅+0=η ∅+η ∅ by simpa using dz)).symm
      exact ca.trans da.symm
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
    have eb : Circulation (graph n) (blade hw a) := (arc_cycle (by decide : 0<1) hw a).2.1
    have left : (T ∆ blade hw a).toLeft = A.erase a := by
      ext z
      rw [←rim] at ha ⊢
      have inside : Sum.inl a ∈ T := by simpa using ha
      by_cases hz : z=a
      · subst z; simp [blade_edges,mem_symmDiff,inside]
      · simp [blade_edges,mem_symmDiff,hz]
    have eq := ih (A.erase a) (erase_ssubset ha) _ (xor_circulation et eb) left
    rw [lc _ _ et eb,le _ _ et eb,same] at eq
    exact add_right_cancel eq


omit [NeZero n] in
private theorem pair_arc (hw : 2<n) (a : ZMod n) :
    arc (k:=2) hw a = blade (by omega) a ∆ blade (by omega) (a+1) := by
  have pair : interval 2 hw a = {a,a+1} := by
    ext z; rw [interval_mem]
    simp [Fin.exists_fin_two,eq_comm]
  have diff1 := endpoint_apart (k:=1) (by decide) (by omega : 1<n) a
  have diff2 := endpoint_apart (k:=2) (by decide) hw a
  have diff3 := endpoint_apart (k:=1) (by decide) (by omega : 1<n) (a+1)
  simp only [Nat.cast_one,Nat.cast_ofNat] at diff1 diff2 diff3
  have add : a+1+1=a+2 := by ring
  rw [add] at diff3
  ext e; cases e with
  | inl x =>
    simp only [arc,blade_edges,pair,mem_symmDiff,inl_mem_disjSum,mem_insert,mem_singleton]
    grind only
  | inr x =>
    simp only [arc,blade_edges,add,mem_symmDiff,inr_mem_disjSum,mem_insert,mem_singleton,Nat.cast_ofNat]
    grind only

private def active (hw : 1<n) (χ : Finset (RimEdges n) → ZMod 2) :=
  univ.filter (fun a : ZMod n => χ (blade hw a) ≠ 0)

private def transitions (A : Finset (ZMod n)) :=
  univ.filter (fun a : ZMod n => ¬ (a∈A ↔ a+1∈A))

private def exits (A : Finset (ZMod n)) :=
  univ.filter (fun a : ZMod n => a∈A ∧ a+1∉A)

private theorem transitions_eq (A : Finset (ZMod n)) :
    (transitions A).card = 2*(exits A).card := by
  let tag (a : ZMod n) : ℤ := if a∈A then 1 else 0
  have point (a : ZMod n) :
      (if ¬(a∈A ↔ a+1∈A) then (1:ℤ) else 0) =
        2*(if a∈A ∧ a+1∉A then 1 else 0) + tag (a+1) - tag a := by
    by_cases p : a∈A <;> by_cases q : a+1∈A <;> norm_num [p,q,tag]
  have shift : (∑ a : ZMod n,tag (a+1)) = ∑ a,tag a :=
    Equiv.sum_comp (Equiv.addRight (1:ZMod n)) tag
  have eq := sum_congr (s₁:=univ) rfl (fun a _ => point a)
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,shift,add_sub_cancel_right] at eq
  simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at eq
  unfold transitions exits
  exact_mod_cast eq

private theorem exits_pos (A : Finset (ZMod n)) (p : A.Nonempty) (proper : A≠univ) :
    0 < (exits A).card := by
  by_contra! none
  have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero none)
  have step (a : ZMod n) (h : a∈A) : a+1∈A := by
    by_contra miss
    have here : a∈exits A := mem_filter.mpr ⟨mem_univ _,h,miss⟩
    simp [empty] at here
  obtain ⟨a, inA⟩ := p
  have reach (j : ℕ) : a+(j:ZMod n) ∈ A := by
    induction j with
    | zero => simpa using inA
    | succ j ih => simpa [add_assoc] using step _ ih
  apply proper (eq_univ_iff_forall.mpr ?_)
  intro x
  simpa using reach (x-a).val

/-- A lower bound using only real arcs of lengths one and two. -/
private theorem two_layers (t : ℕ) (enough : 2≤t)
    (χ : Finset (RimEdges (t+2)) → ZMod 2) (lc : Character (graph (t+2)) χ) :
    let A := active (by omega : 1<t+2) χ
    (A.card:ℝ)/4 + ((transitions A).card:ℝ)/8 ≤
      ∑ i : ArcIndex t, if χ (edges (Nat.lt_succ_self (t+1)) i) ≠ 0 then fullWeight t i else 0 := by
  dsimp only
  let A := active (by omega : 1<t+2) χ
  let term := fun i : ArcIndex t => if χ (edges (Nat.lt_succ_self (t+1)) i) ≠ 0 then fullWeight t i else 0
  let layer := fun j : Fin (t+1) => ∑ a : ZMod (t+2),term (some (j,a))
  have nonneg (i : ArcIndex t) : 0 ≤ term i := by
    dsimp [term]; split; exact (fullWeight_bounds t i).1; rfl
  let i0 : Fin (t+1) := ⟨0,by omega⟩
  let i1 : Fin (t+1) := ⟨1,by omega⟩
  have p0 (a : ZMod (t+2)) : term (some (i0,a)) = if a∈A then (1/4:ℝ) else 0 := by
    have t0 : 0≠t := by omega
    simp [term,A,active,edges,i0,blade,fullWeight,fullPower,dyadicWeight,t0]
    norm_num
  have p1 (a : ZMod (t+2)) : term (some (i1,a)) =
      if a∈transitions A then (1/8:ℝ) else 0 := by
    have t1 : 1≠t := by omega
    have eq := lc _ _ (arc_cycle (by decide : 0<1) (by omega : 1<t+2) a).2.1
      (arc_cycle (by decide : 0<1) (by omega : 1<t+2) (a+1)).2.1
    change χ (blade _ a ∆ blade _ (a+1)) = χ (blade _ a) + χ (blade _ (a+1)) at eq
    have parity (a b : ZMod 2) : a+b=0 ↔ (a≠0 ↔ b≠0) := by decide +revert
    simp [term,transitions,A,active,edges,i1,fullWeight,fullPower,dyadicWeight,t1,pair_arc,eq,parity]
    norm_num
  have first : layer i0 = (A.card:ℝ)/4 := by simp [layer,p0]; ring
  have second : layer i1 = ((transitions A).card:ℝ)/8 := by simp [layer,p1]; ring
  have sub := sum_le_sum_of_subset_of_nonneg (s:={i0,i1}) (t:=univ) (f:=layer) (subset_univ _)
    (fun j _ _ => sum_nonneg (fun a _ => nonneg _))
  have diff : i0≠i1 := by intro h; have v := congrArg Fin.val h; simp [i0,i1] at v
  rw [sum_pair diff,first,second] at sub
  change _ ≤ ∑ i,term i
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  linarith only [sub,nonneg none]


/-- The same arc weights that give the strict entropy score satisfy the
odd-load bound for every nonzero binary character on the actual wheel. -/
theorem fullWeight_characters (t : ℕ) (enough : 2≤t)
    (χ : Finset (RimEdges (t+2)) → ZMod 2) (lc : Character (graph (t+2)) χ)
    (nz : NontrivialCharacter (graph (t+2)) χ) :
    1 ≤ ∑ i : ArcIndex t, if χ (edges (Nat.lt_succ_self (t+1)) i) ≠ 0 then fullWeight t i else 0 := by
  let hw : 1<t+2 := by omega
  let A := active hw χ
  have mem (a) : a∈A ↔ χ (blade hw a)≠0 := by simp [A,active]
  have bits (a b : ZMod 2) : a=b ↔ (a≠0 ↔ b≠0) := by decide +revert
  have p : A.Nonempty := by
    by_contra! empty
    have z : Character (graph (t+2)) (fun _ => 0) := by intro _ _ _ _; simp
    have same (a) : χ (blade hw a) = 0 := by
      by_contra h
      have inA := (mem a).mpr h
      simp [empty] at inA
    obtain ⟨T,ev,odd⟩ := nz
    exact odd (character_ext_blades hw lc z same T ev)
  have coordinate (e : RimEdges (t+2)) (support : ∀ a,a∈A ↔ e∈blade hw a) :
      1 ≤ ∑ i : ArcIndex t, if χ (edges (Nat.lt_succ_self (t+1)) i) ≠ 0 then fullWeight t i else 0 := by
    have same (a) : χ (blade hw a)=chi (blade hw a) e := by
      apply (bits ..).mpr
      by_cases hit : e∈blade hw a <;> simp [chi,hit,←mem,support]
    have matchEdge (i : ArcIndex t) : χ (edges (Nat.lt_succ_self (t+1)) i) ≠ 0 ↔
        e∈edges (Nat.lt_succ_self (t+1)) i := by
      have ev : Circulation (graph (t+2)) (edges (Nat.lt_succ_self (t+1)) i) := by
        cases i with
        | none => exact rim_cycle.2.1
        | some ij => exact (arc_cycle (by omega) (lt_of_le_of_lt ij.1.isLt (Nat.lt_succ_self (t+1))) _).2.1
      rw [character_ext_blades hw lc (coord_linear _ e) same _ ev]
      by_cases hit : e∈edges (Nat.lt_succ_self (t+1)) i <;> simp [chi,hit]
    simpa only [matchEdge] using (show 1 ≤
      ∑ i : ArcIndex t, if e∈edges (Nat.lt_succ_self (t+1)) i then fullWeight t i else 0 from
      (fullWeight_load t e).ge)
  have first := two_layers t enough χ lc
  change (A.card:ℝ)/4 + ((transitions A).card:ℝ)/8 ≤ _ at first
  rw [transitions_eq] at first
  push_cast at first
  by_cases many : 4≤A.card
  · have size : (4:ℝ) ≤ A.card := by exact_mod_cast many
    linarith only [first,size,Nat.cast_nonneg (α:=ℝ) (exits A).card]
  by_cases one : A.card=1
  · obtain ⟨a,eq⟩ := card_eq_one.mp one
    exact coordinate (.inl a) (fun b => by simp [eq,blade_edges,eq_comm])
  by_cases two : A.card=2
  · by_cases adjacent : ∃ a ∈ A,a+1∈A
    · obtain ⟨a,ha,hb⟩ := adjacent
      have ne : a≠a+1 := by simpa using endpoint_apart (k:=1) (by decide) hw a
      have eq : ({a,a+1}:Finset _) = A := eq_of_subset_of_card_le
        (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [two,ne])
      exact coordinate (.inr (a+1)) (fun b => by rw [←eq,blade_edges]; simp [eq_comm,or_comm])
    · have eq : exits A = A := by
        ext a
        simp only [exits,mem_filter,mem_univ,true_and]
        exact ⟨And.left,fun h => ⟨h,fun h' => adjacent ⟨a,h,h'⟩⟩⟩
      rw [eq,two] at first
      apply le_trans _ first
      norm_num
  · have size : A.card=3 := by have hn := Finset.card_pos.mpr p; omega
    have proper : A≠univ := by
      intro h
      rw [h,card_univ,ZMod.card] at size
      omega
    have ht := exits_pos A p proper
    have h : (1:ℝ) ≤ (exits A).card := by exact_mod_cast ht
    rw [size] at first
    push_cast at first
    linarith only [first,h]

/-- Full Appendix C source, transported to the actual physical edge
labelling of the wheel, with unit loads, all nonzero character loads,
the half cap and strict surplus over the target rank. -/
theorem wheel_strong_source (d : KernelDiagram) (t : ℕ) (enough : 10 ≤ t)
    (L : Relabelling (graph (t+2)) d.graph) :
    ∃ w : ↥(cycles d.graph) → ℝ, (∀ c, 0≤w c ∧ w c≤1/2) ∧
      (∀ e, (∑ c, if e∈c.val then w c else 0)=1) ∧ fullCharacterLoad d w ∧
      (3398/1557:ℝ)*(d.m-(d.n:ℝ)+1) < ∑ c,entropyValue (w c) := by
  obtain ⟨w,bounded,unit,score,transfer⟩ := wheel_source d t enough L
  refine ⟨w,bounded,unit,?_,score⟩
  intro χ lc nz
  let push (S : Finset (RimEdges (t+2))) := S.map L.edge.toEmbedding
  let ψ := χ ∘ push
  have linear : Character (graph (t+2)) ψ := by
    intro S T es et
    have eq : push (S ∆ T) = push S ∆ push T := by
      ext e; simp only [push, mem_symmDiff,mem_map_equiv]
    simpa only [ψ,Function.comp_apply,eq] using lc _ _ ((L.even S).mpr es) ((L.even T).mpr et)
  obtain ⟨T,et,odd⟩ := nz
  let S := T.map L.edge.symm.toEmbedding
  have eq : push S = T := by ext e; simp [push,S]
  have nz' : NontrivialCharacter (graph (t+2)) ψ :=
    ⟨S,(L.even S).mp (by change Circulation d.graph (push S); rwa [eq]),by simpa [ψ,eq] using odd⟩
  rw [transfer (fun S x => if χ S≠0 then x else 0) (fun _ => by simp)]
  exact fullWeight_characters t (by omega) ψ linear nz'


end
end DistinctCycleLengths.V2.TwoState.Hull.Wheel
