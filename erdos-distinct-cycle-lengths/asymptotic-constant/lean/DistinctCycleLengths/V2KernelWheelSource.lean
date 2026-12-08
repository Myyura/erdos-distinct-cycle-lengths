module
public import DistinctCycleLengths.V2KernelWheelPayment
public import DistinctCycleLengths.V2KernelCatalogueReduction

/-! The dyadic arc source on a wheel of arbitrary rim length, with the
full finite sum (including the exceptional run of length `n-1`). -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Wheel
open Finset Real Mesh Mesh.EarCount Mesh.Subdivision
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev wheelKappa : ℚ := 1699/2000
abbrev wheelSlope : ℚ := 4/3 + wheelKappa

def arcSource (p : ℕ) : ℚ := (8/3-wheelKappa+wheelKappa*p) / (2:ℚ)^p

theorem entropy_dyadic (p : ℕ) :
    entropyValue (dyadicWeight p : ℝ) = (arcSource p : ℝ) := by
  have eq : Real.log (dyadicWeight p : ℝ) = -((p:ℝ)*Real.log 2) := by
    simp [dyadicWeight,one_div,Real.log_inv,Real.log_pow]
  unfold entropyValue
  rw [eq]
  unfold arcSource dyadicWeight wheelKappa kappa
  push_cast
  field_simp [(Real.log_pos (by norm_num : 1 < (2:ℝ))).ne']
  ring

private theorem geometric_totals (t : ℕ) :
    (∑ j ∈ range t, dyadicWeight (j+2)) = 1/2 - 1/(2:ℚ)^(t+1) ∧
    (∑ j ∈ range t, ((j:ℚ)+1)*dyadicWeight (j+2)) = 1 - (t+2)/(2:ℚ)^(t+1) ∧
    (∑ j ∈ range t, arcSource (j+2)) = wheelSlope - (8/3+wheelKappa*(t+2))/(2:ℚ)^(t+1) := by
  induction t with
  | zero => norm_num [wheelKappa,wheelSlope]
  | succ t ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [sum_range_succ,a,b,c]
    push_cast
    simp only [dyadicWeight,arcSource,pow_succ]
    push_cast
    exact ⟨by ring,by ring,by ring⟩

/-- With `n=t+2`, all arcs of lengths `1..t` occur at the ordinary
dyadic probability, while the full rim and the `n` longest arcs have
the common exceptional weight `2^(1-n)`. -/
def wheelScore (t : ℕ) : ℚ :=
  (t+2)*(∑ j ∈ range t, arcSource (j+2)) + (t+3)*arcSource (t+1)

theorem wheelScore_closed (t : ℕ) :
    wheelScore t = (t+2)*wheelSlope + (8/3-wheelKappa*(t+4))/(2:ℚ)^(t+1) := by
  unfold wheelScore
  rw [(geometric_totals t).2.2]
  simp [arcSource,wheelSlope,wheelKappa]
  ring

theorem wheel_twelve_margin :
    wheelScore 10-(3398/1557:ℚ)*12 = 237487/354304000 := by decide +kernel

theorem wheelScore_pays (t : ℕ) (enough : 10 ≤ t) :
    (3398/1557:ℚ)*(t+2) < wheelScore t := by
  induction t, enough using Nat.le_induction with
  | base => have h := wheel_twelve_margin; norm_num at h ⊢; linarith only [h]
  | succ t ht ih =>
    rw [wheelScore_closed] at ih ⊢
    push_cast
    have inc : (8/3-wheelKappa*(t+4))/(2:ℚ)^(t+1) ≤
        (8/3-wheelKappa*((t:ℚ)+1+4))/(2:ℚ)^(t+1+1) := by
      rw [pow_succ _ (t+1)]
      have pos : 0 < (2:ℚ)^(t+1) := by positivity
      apply (div_le_div_iff₀ pos (mul_pos pos (by norm_num))).mpr
      have num : (8/3-wheelKappa*((t:ℚ)+4))*2 ≤ 8/3-wheelKappa*((t:ℚ)+1+4) := by
        have ht' : (10:ℚ) ≤ t := by exact_mod_cast ht
        norm_num [wheelKappa] at ⊢; linarith
      nlinarith only [mul_le_mul_of_nonneg_right num pos.le]
    have slope : (3398/1557:ℚ) < wheelSlope := by norm_num [wheelSlope,wheelKappa]
    linarith only [ih,inc,slope]


abbrev ArcIndex (t : ℕ) := Option (Fin (t+1) × ZMod (t+2))

def fullPower (t : ℕ) (i : Fin (t+1)) := if i.val=t then t+1 else i.val+2

def fullWeight (t : ℕ) (i : ArcIndex t) : ℝ :=
  (dyadicWeight (i.elim (t+1) (fun a => fullPower t a.1)) : ℝ)

private theorem sum_power (t : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ i : Fin (t+1), f i (fullPower t i)) =
    (∑ j ∈ range t,f j (j+2)) + f t (t+1) := by
  rw [Fin.sum_univ_castSucc,←Fin.sum_univ_eq_sum_range (fun j => f j (j+2))]
  simp only [fullPower,Fin.val_castSucc,Fin.val_last,ite_true]
  exact congrArg (· + f t (t+1)) (sum_congr rfl (fun i _ => by simp [Nat.ne_of_lt i.isLt]))

theorem fullWeight_load (t : ℕ) (e : ZMod (t+2) ⊕ ZMod (t+2)) :
    (∑ i : ArcIndex t, if e ∈ edges (Nat.lt_succ_self (t+1)) i then fullWeight t i else 0) = 1 := by
  have ⟨a,b,_⟩ := geometric_totals t
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  rcases e with x|x
  · simp only [edges,rim,inl_mem_disjSum,mem_univ,ite_true,fullWeight, Option.elim_none,
      Option.elim_some,rim_load]
    exact_mod_cast (show dyadicWeight (t+1) + ∑ i : Fin (t+1), ((i:ℚ)+1) * dyadicWeight (fullPower t i) = 1 by
      rw [sum_power t (fun j p => ((j:ℚ)+1)*dyadicWeight p),b]
      simp [dyadicWeight]; ring)
  · simp only [edges,rim,inr_mem_disjSum,notMem_empty,ite_false,zero_add,fullWeight, Option.elim_some]
    simp_rw [spoke_load (Nat.zero_lt_succ _)]
    exact_mod_cast (show (∑ i : Fin (t+1), 2*dyadicWeight (fullPower t i)) = 1 by
      rw [←mul_sum,sum_power t (fun _ p => dyadicWeight p),a]
      simp [dyadicWeight])

theorem fullWeight_score (t : ℕ) :
    (∑ i : ArcIndex t, entropyValue (fullWeight t i)) = (wheelScore t : ℝ) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [fullWeight,Option.elim_some,Option.elim_none,entropy_dyadic,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,←mul_sum]
  exact_mod_cast (show arcSource (t+1) + (t+2:ℚ) * ∑ i : Fin (t+1), arcSource (fullPower t i) = wheelScore t by
    rw [sum_power t (fun _ p => arcSource p)]
    unfold wheelScore
    ring)

theorem fullWeight_bounds (t : ℕ) (i : ArcIndex t) :
    0 ≤ fullWeight t i ∧ fullWeight t i ≤ 1/2 := by
  let p := i.elim (t+1) (fun a => fullPower t a.1)
  have pos : 0 < p := by
    cases i with
    | none => simp [p]
    | some a => dsimp [p,fullPower]; split <;> omega
  have large : (2:ℝ) ≤ 2^p := by
    simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (show 1 ≤ p from pos)
  change 0 ≤ ((dyadicWeight p : ℚ):ℝ) ∧ ((dyadicWeight p : ℚ):ℝ) ≤ 1/2
  unfold dyadicWeight
  push_cast
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) large⟩

/-- The arc source gives actual entropy weights in every labelling of a
wheel with at least twelve rim vertices. -/
theorem wheel_source (d : KernelDiagram) (t : ℕ) (enough : 10 ≤ t)
    (L : Relabelling (graph (t+2)) d.graph) :
    ∃ w : ↥(cycles d.graph) → ℝ, (∀ c, 0 ≤ w c ∧ w c ≤ 1/2) ∧
      (∀ e, (∑ c, if e∈c.val then w c else 0) = 1) ∧
      (3398/1557:ℝ)*(d.m-(d.n:ℝ)+1) < ∑ c,entropyValue (w c) ∧
      ∀ F : Finset (Fin d.m) → ℝ → ℝ, (∀ S,F S 0=0) →
        (∑ c,F c.val (w c)) = ∑ i : ArcIndex t,
          F ((edges (Nat.lt_succ_self (t+1)) i).map L.edge.toEmbedding) (fullWeight t i) := by
  let lt : t+1<t+2 := Nat.lt_succ_self _
  let family (i : ArcIndex t) := (edges lt i).map L.edge.toEmbedding
  have valid (i) : family i ∈ cycles d.graph := by
    apply (mem_cycles_iff ..).mpr
    apply circuit_iff.mp
    apply L.circuit
    cases i with
    | none => exact rim_cycle
    | some ij => exact arc_cycle (by omega) (lt_of_le_of_lt ij.1.isLt lt) _
  let emb : ArcIndex t ↪ ↥(cycles d.graph) :=
    ⟨fun i => ⟨family i,valid i⟩,fun _ _ h => unique_edges lt (map_injective _ (congrArg Subtype.val h))⟩
  let w (c : ↥(cycles d.graph)) : ℝ :=
    if h : ∃ i, emb i=c then fullWeight t h.choose else 0
  have atEmb (i) : w (emb i)=fullWeight t i := by
    have has : ∃ j, emb j=emb i := ⟨i,rfl⟩
    simp only [w,dite_eq_left has,emb.injective has.choose_spec]
  have transfer (F : ↥(cycles d.graph) → ℝ → ℝ) (fz : ∀ c,F c 0=0) :
      (∑ c, F c (w c)) = ∑ i,F (emb i) (fullWeight t i) := by
    calc
      _ = ∑ c ∈ univ.map emb, F c (w c) := by
        symm
        apply sum_subset (subset_univ _)
        intro c _ off
        have miss : ¬∃ i,emb i=c := by simpa using off
        simp [w,miss,fz]
      _ = _ := by simp [sum_map,atEmb]
  refine ⟨w,fun c => ?_,fun e => ?_,?_,fun F z => transfer (fun c => F c.val) (fun c => z c.val)⟩
  · unfold w
    split
    · exact fullWeight_bounds t _
    · norm_num
  · rw [transfer (fun c x => if e∈c.val then x else 0) (fun _ => by simp)]
    obtain ⟨z,rfl⟩ := L.edge.surjective e
    simpa [emb,family] using fullWeight_load t z
  · rw [transfer (fun _ x => entropyValue x) (fun _ => by simp [entropyValue]),fullWeight_score]
    have edgesN := Fintype.card_congr L.edge
    have vertsN := Fintype.card_congr L.vert
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_option,ZMod.card] at edgesN vertsN
    rw [←edgesN,←vertsN]
    push_cast
    have bound := (Rat.cast_lt (K:=ℝ)).mpr (wheelScore_pays t enough)
    push_cast at bound
    linarith only [bound]

theorem wheel_entropy_weights (d : KernelDiagram) (t : ℕ) (enough : 10 ≤ t)
    (L : Relabelling (graph (t+2)) d.graph) : d.hasEntropyWeights := by
  obtain ⟨w,bounded,unit,score,_⟩ := wheel_source d t enough L
  exact ⟨w,bounded,unit,score.le⟩

end
end DistinctCycleLengths.V2.TwoState.Hull.Wheel
