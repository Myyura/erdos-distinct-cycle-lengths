module
public import DistinctCycleLengths.V2HullCoverage

/-! Products of ordinary and positive kernel labels in both common states.
The separate series label is the identity at a two-sum. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Real
noncomputable section

abbrev Pair := Bool → Label
def product (x y : Pair) : Pair := fun s => star (x s) (y s)
def word (is : List (Fin 5)) : Pair := fun s => wordLabel s is
def Good (x : Pair) (d : ℝ) : Prop :=
  (∀ s, 0 < (x s).weight) ∧ Tilted probability tiltRate d (x true) (x false)

def Generated (x : Pair) : Prop :=
  (∃ is, x = word is) ∨ Good x kernelThreshold

private theorem relax {x d e} (g : Good x d) (h : e ≤ d) : Good x e := by
  obtain ⟨p,h₁,h₂⟩ := g
  exact ⟨p,by linarith only [h₁,h],by linarith only [h₂,h]⟩

private theorem mul_good {x y a b} (hx : Good x a) (hy : Good y b) : Good (product x y) (a+b) :=
  ⟨fun s => mul_pos (mul_pos (by norm_num) (hx.1 s)) (hy.1 s),
    tilted_star (hx.1 true) (hx.1 false) (hy.1 true) (hy.1 false) hx.2 hy.2⟩

theorem kernel_generated {w : ℝ} (hw : 0 < w) : Generated (fun _ => ⟨w,kernelHeight w⟩) := by
  right
  refine ⟨fun _ => hw,?_⟩
  simp only [Tilted,kernel_deficit hw]
  constructor <;> apply le_of_eq <;> ring

theorem word_product (is js : List (Fin 5)) : product (word is) (word js) = word (is++js) := by
  funext s
  change star (wordLabel s is) (wordLabel s js) = wordLabel s (is++js)
  induction is with
  | nil => exact (label_algebra (wordLabel s js) identityLabel identityLabel).2.1
  | cons i is ih =>
    change star (star (generator s i) (wordLabel s is)) (wordLabel s js) = star (generator s i) (wordLabel s (is++js))
    rw [(label_algebra _ _ _).1,ih]

theorem generated_product {x y : Pair} (hx : Generated x) (hy : Generated y) : Generated (product x y) := by
  rcases hx with ⟨is,rfl⟩|g₁ <;> rcases hy with ⟨js,rfl⟩|g₂
  · exact Or.inl ⟨_,word_product ..⟩
  · exact Or.inr (relax (mul_good (x := word is) (word_tilt is) g₂) (le_add_of_nonneg_left (by positivity)))
  · exact Or.inr (relax (mul_good g₁ (y := word js) (word_tilt js)) (le_add_of_nonneg_right (by positivity)))
  · exact Or.inr (relax (mul_good g₁ g₂) (by norm_num [kernelThreshold,alpha,beta,kappa]))

theorem generated_two_sum {x y : Pair} (hx : Generated x) (hy : Generated y) :
    Generated (fun s => twoSum (x s) (y s)) := by
  have single : (fun _ : Bool => extraLabel) = word [0] := by
    funext s; cases s <;> norm_num [word,wordLabel,star,identityLabel,join,extraLabel,generator,statePair]
  have eq : (fun s => twoSum (x s) (y s)) = product (product x y) (fun _ => extraLabel) :=
    funext fun s => (label_algebra (x s) (y s) (y s)).2.2.2
  rw [eq]
  exact generated_product (generated_product hx hy) (Or.inl ⟨_,single⟩)

theorem generated_paid {x : Pair} (hx : Generated x) (t : ℝ) :
    let m := mean probability (x true) (x false)
    m.height-m.weight*t ≤ hullPrice lines t := by
  rcases hx with ⟨is,rfl⟩ | ⟨p,tilts⟩
  · exact ordinary_word_paid is t
  · have hu : 0 < (probability:ℝ) := by norm_num [probability]
    have hv : (probability:ℝ)<1 := by norm_num [probability]
    have hm := tilted_mean temperature_pos.le hu.le hv.le (p true) (p false)
      (show (0:ℝ) ≤ tiltRate by norm_num [tiltRate]) tilts.1 tilts.2
    have slope : 0 < (mean probability (x true) (x false)).weight :=
      add_pos (mul_pos hu (p true)) (mul_pos (sub_pos.mpr hv) (p false))
    apply le_trans _ (exponential_le lines t)
    apply exponential_envelope temperature_pos slope
    rw [show temperature*log 2 = beta from div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
    exact le_trans (by norm_num [kernelThreshold,centre,alpha,beta,kappa]) hm

theorem series_paid (t : ℝ) : seriesLabel.height-seriesLabel.weight*t ≤ hullPrice lines t := by
  have eq : vertex 71 = ((1,2) : QPoint) := by decide +kernel
  have m : vertex 71 ∈ lines := List.mem_map.mpr ⟨71,List.mem_range.mpr (by decide +kernel),rfl⟩
  have r := member_le m t
  simpa only [eq,atLength,Rat.cast_one,Rat.cast_ofNat,seriesLabel] using r

end
end DistinctCycleLengths.V2.TwoState.Hull
