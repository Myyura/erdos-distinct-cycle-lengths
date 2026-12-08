module
public import DistinctCycleLengths.V2TwoStateGenerators

/-! Exhaustive integer enumeration of the small-deficit words. The lower
bounds rounded down to millionths already give only 805 multiplicity
vectors, even without a cutoff on the mean weight. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset Real
open scoped Classical

def ticks (i : Fin 5) : ℕ := ![111833,12735,8736,75869,51971] i

theorem ticks_gain (i : Fin 5) : (gain i : ℝ) = ticks i / 1000000 := by
  fin_cases i <;> norm_num [gain,ticks]

/-- Enumerate multiplicities for a fixed ordering of generator types. -/
def choices : List (Fin 5) → ℕ → List (List ℕ)
  | [], _ => [[]]
  | i :: is, b => (List.range (b/ticks i+1)).flatMap fun n =>
      (choices is (b-n*ticks i)).map (n :: ·)

def score (types : List (Fin 5)) (counts : List ℕ) :=
  (List.zipWith (fun i n => n*ticks i) types counts).sum

theorem choices_iff (types : List (Fin 5)) (b : ℕ) (counts : List ℕ) :
    counts ∈ choices types b ↔ counts.length = types.length ∧ score types counts ≤ b := by
  induction types generalizing b counts with
  | nil =>
    cases counts <;> simp [choices,score]
  | cons i tail ih =>
    have hpos : 0 < ticks i := by fin_cases i <;> decide
    cases counts with
    | nil => simp [choices]
    | cons n rest =>
      simp only [choices,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,score,List.zipWith_cons_cons,List.sum_cons]
      change (∃ a, a < b/ticks i+1 ∧ ∃ r ∈ choices tail (b-a*ticks i), a=n ∧ r=rest) ↔ _
      constructor
      · rintro ⟨_,ha,_,hr,rfl,rfl⟩
        obtain ⟨len,sub⟩ := (ih _ _).mp hr
        have mul := (Nat.le_div_iff_mul_le hpos).mp (Nat.le_of_lt_succ ha)
        exact ⟨len,by unfold score at sub; omega⟩
      · rintro ⟨hlen,hs⟩
        have mul : n*ticks i ≤ b := by omega
        exact ⟨n,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hpos).mpr mul),rest,
          (ih _ _).mpr ⟨hlen,by unfold score; omega⟩,rfl,rfl⟩

def ordinaryTypes : List (Fin 5) := [0,1,2,3,4]
def catalogue := choices ordinaryTypes 222876

theorem catalogue_size : catalogue.length = 805 := by decide +kernel

theorem catalogue_exact (ns : List ℕ) :
    ns ∈ catalogue ↔ ns.length = 5 ∧ (score ordinaryTypes ns : ℝ)/1000000 < kernelThreshold := by
  rw [catalogue,choices_iff]
  have eq : kernelThreshold = 1136/5097 := by norm_num [kernelThreshold,alpha,beta,kappa]
  rw [eq]
  change _ ∧ score ordinaryTypes ns ≤ 222876 ↔ _
  apply and_congr_right
  intro _
  set q := score ordinaryTypes ns
  constructor
  · intro small
    have hi : (q:ℝ) ≤ 222876 := by exact_mod_cast small
    linarith
  · intro small
    by_contra! h
    have hi : (222877:ℝ) ≤ q := by exact_mod_cast h
    linarith

noncomputable def wordLabel (s : Bool) : List (Fin 5) → Label
  | [] => identityLabel
  | i::is => star (generator s i) (wordLabel s is)

def wordTicks (is : List (Fin 5)) : ℕ := (is.map ticks).sum

theorem word_tilt (is : List (Fin 5)) :
    (∀ s, 0 < (wordLabel s is).weight) ∧
    Tilted probability tiltRate ((wordTicks is : ℝ)/1000000) (wordLabel true is) (wordLabel false is) := by
  induction is with
  | nil =>
    refine ⟨fun _ => by norm_num [wordLabel,identityLabel],?_⟩
    have eq : deficit temperature identityLabel = 0 := by norm_num [deficit,identityLabel]
    simp [Tilted,wordLabel,wordTicks,eq]
    ring_nf
    exact le_rfl
  | cons i is ih =>
    obtain ⟨hpos,ht⟩ := ih
    have gen := generator_checks i
    have h := tilted_star (gen.1 true).1 (gen.1 false).1 (hpos true) (hpos false) gen.2.2 ht
    rw [ticks_gain] at h
    simp only [wordLabel, wordTicks,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact ⟨fun s => mul_pos (mul_pos (by norm_num) (gen.1 s).1) (hpos s), h⟩

/-- All ordinary words beyond the finite catalogue lie below the same
exponential at every real argument. -/
theorem word_envelope (is : List (Fin 5)) (hs : 222877 ≤ wordTicks is) (t : ℝ) :
    let m := mean probability (wordLabel true is) (wordLabel false is)
    m.height-m.weight*t ≤ temperature*exp ((alpha*(8/3-kappa)-t)/temperature-1) := by
  have pr : 0 < (probability:ℝ) := by norm_num [probability]
  have pv : (probability:ℝ) < 1 := by norm_num [probability]
  obtain ⟨pos,tilts⟩ := word_tilt is
  have hm := tilted_mean temperature_pos.le pr.le pv.le (pos true) (pos false)
    (show (0:ℝ) ≤ tiltRate by norm_num [tiltRate]) tilts.1 tilts.2
  have slope : 0 < (mean probability (wordLabel true is) (wordLabel false is)).weight :=
    add_pos (mul_pos pr (pos true)) (mul_pos (sub_pos.mpr pv) (pos false))
  apply exponential_envelope temperature_pos slope
  rw [show temperature*log 2 = beta from div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
  have large : (222877:ℝ) ≤ wordTicks is := by exact_mod_cast hs
  apply le_trans _ hm
  norm_num [alpha,beta,kappa]
  linarith

def expand (is : List (Fin 5)) (ns : List ℕ) := (List.zipWith (fun i n => List.replicate n i) is ns).flatten

private theorem expand_ticks (is : List (Fin 5)) (ns : List ℕ) :
    wordTicks (expand is ns) = score is ns := by
  induction is generalizing ns with
  | nil => simp [wordTicks,expand,score]
  | cons i is ih =>
    cases ns with
    | nil => simp [wordTicks,expand,score]
    | cons n ns =>
      change ((List.replicate n i ++ expand is ns).map ticks).sum = n*ticks i+score is ns
      simp [List.map_append,← ih ns,wordTicks]

private theorem wordLabel_perm {is js : List (Fin 5)} (p : is.Perm js) (s : Bool) :
    wordLabel s is = wordLabel s js := by
  induction p with
  | nil => rfl
  | cons i _ ih => simp [wordLabel,ih]
  | swap i j is =>
    have comm (x y : Label) : star x y = star y x := by
      cases x; cases y; simp only [star,join,Label.mk.injEq]; constructor <;> ring
    change star _ (star _ _) = star _ (star _ _)
    rw [← (label_algebra ..).1,comm (generator s j) (generator s i),(label_algebra ..).1]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Every ordered product either has one of the 805 tabulated pairs of
state labels, or is bounded by the exponential at all lengths. -/
theorem ordinary_coverage (is : List (Fin 5)) :
    (∃ ns ∈ catalogue, ∀ s, wordLabel s is = wordLabel s (expand ordinaryTypes ns)) ∨
    ∀ t : ℝ, let m := mean probability (wordLabel true is) (wordLabel false is)
      m.height-m.weight*t ≤ temperature*exp ((alpha*(8/3-kappa)-t)/temperature-1) := by
  by_cases h : 222877 ≤ wordTicks is
  · exact Or.inr (word_envelope is h)
  · let ns := ordinaryTypes.map (fun i => is.count i)
    have perm : is.Perm (expand ordinaryTypes ns) := by
      apply List.perm_iff_count.mpr
      intro i
      fin_cases i <;> simp [expand,ns,ordinaryTypes,List.count_replicate]
    have eq : score ordinaryTypes ns = wordTicks is := (expand_ticks _ _).symm.trans (perm.map ticks).sum_eq.symm
    have mem : ns ∈ catalogue := (choices_iff _ _ _).mpr ⟨by simp [ns],eq ▸ (by omega)⟩
    exact Or.inl ⟨ns,mem,wordLabel_perm perm⟩

end DistinctCycleLengths.V2.TwoState
