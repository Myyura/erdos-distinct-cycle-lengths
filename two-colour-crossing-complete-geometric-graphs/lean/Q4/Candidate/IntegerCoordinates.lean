import Q4.Candidate.ConstructedReduction

/-! A computable positive common-denominator dilation converts every finite
rational drawing to integer coordinates. The labels, every freely chosen edge
colour, and the integer threshold are unchanged. The explicit output bound
is a bound on coordinate magnitude; no machine-time theorem is asserted. -/
namespace Q4.Candidate.IntegerCoordinates
open Q4.Candidate.ConvexSeparation Q4.Candidate.CompleteDrawing
open Q4.Candidate.CompleteInput Q4.Candidate.ProgramPlacement
open Q4.Candidate.RationalEncoding Q4.Candidate.ConvexBackground
open scoped BigOperators

/-- Reduced numerator and denominator inherit any integral encoding bound. -/
theorem reduced_bounds {q : ℚ} {H : ℕ} (h : Bounded q H) :
    q.num.natAbs ≤ H ∧ q.den ≤ H := by
  obtain ⟨n,d,hn,hd,hd0,hq⟩ := h
  have hrep : q = Rat.divInt n d := by simpa only [Rat.divInt_eq_div] using hq
  have hdvd : (q.den : ℤ) ∣ d := by rw [hrep]; exact Rat.den_dvd n d
  have hdle := Int.natAbs_le_of_dvd_ne_zero hdvd hd0
  have hdH : d.natAbs ≤ H := by
    exact_mod_cast (show (d.natAbs : ℤ) ≤ H by simpa only [Int.natCast_natAbs] using hd)
  have hnH : n.natAbs ≤ H := by
    exact_mod_cast (show (n.natAbs : ℤ) ≤ H by simpa only [Int.natCast_natAbs] using hn)
  refine ⟨?_, (by simpa using hdle.trans hdH)⟩
  by_cases hn0 : n=0
  · simp [hq,hn0]
  · have hndvd : q.num ∣ n := by rw [hrep]; exact Rat.num_dvd n hd0
    exact (Int.natAbs_le_of_dvd_ne_zero hndvd hn0).trans hnH

theorem binaryPoint_reduced_bounds {L : ℕ} {p : Point} (h : BinaryPoint L p) :
    p.1.num.natAbs ≤ 2^L ∧ p.1.den ≤ 2^L ∧
    p.2.num.natAbs ≤ 2^L ∧ p.2.den ≤ 2^L := by
  obtain ⟨nx,dx,ny,dy,hx,hdx,hd0,he,hy,hdy,hdy0,hf⟩ := h
  have h1 : Bounded p.1 (2^L) := ⟨nx,dx,by simpa using hx,by simpa using hdx,hd0,he⟩
  have h2 : Bounded p.2 (2^L) := ⟨ny,dy,by simpa using hy,by simpa using hdy,hdy0,hf⟩
  exact ⟨(reduced_bounds h1).1,(reduced_bounds h1).2,(reduced_bounds h2).1,(reduced_bounds h2).2⟩

/-- The product of all `2N` reduced positive coordinate denominators. -/
def commonDen {N : ℕ} (coords : Fin N → Point) : ℕ :=
  ∏ v, (coords v).1.den * (coords v).2.den

theorem commonDen_pos {N : ℕ} (coords : Fin N → Point) : 0 < commonDen coords := by
  exact Finset.prod_pos (fun v _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _))

theorem den_dvd_commonDen {N : ℕ} (coords : Fin N → Point) (v : Fin N) :
    (coords v).1.den ∣ commonDen coords ∧ (coords v).2.den ∣ commonDen coords := by
  have h := Finset.dvd_prod_of_mem (fun v => (coords v).1.den * (coords v).2.den)
    (Finset.mem_univ v)
  exact ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩

/-- Integer division is exact for every coordinate of the input drawing. -/
def clearCoordinate (D : ℕ) (q : ℚ) : ℤ := q.num * (D / q.den : ℕ)

def integerCoordinates {N : ℕ} (coords : Fin N → Point) : Fin N → Q4.CleanWire.Point :=
  fun v => (clearCoordinate (commonDen coords) (coords v).1,
    clearCoordinate (commonDen coords) (coords v).2)

def dilate (s : ℚ) (p : Point) : Point := (s*p.1,s*p.2)

theorem clearCoordinate_cast (D : ℕ) (q : ℚ) (h : q.den ∣ D) :
    (clearCoordinate D q : ℚ) = (D : ℚ)*q := by
  simp only [clearCoordinate,Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero h]
  calc
    (q.num : ℚ) * ((D : ℚ) / q.den) = (D : ℚ) * ((q.num : ℚ) / q.den) := by ring
    _ = (D : ℚ) * q := by rw [Rat.num_div_den]

theorem integerCoordinates_cast {N : ℕ} (coords : Fin N → Point) (v : Fin N) :
    fromInt (integerCoordinates coords v) = dilate (commonDen coords : ℚ) (coords v) := by
  apply Prod.ext
  · exact clearCoordinate_cast _ _ (den_dvd_commonDen coords v).1
  · exact clearCoordinate_cast _ _ (den_dvd_commonDen coords v).2

theorem commonDen_bound {N L : ℕ} (coords : Fin N → Point) (h : ∀v, BinaryPoint L (coords v)) :
    commonDen coords ≤ 2^(2*N*L) := by
  have hh := Finset.prod_le_pow_card (Finset.univ : Finset (Fin N))
    (fun v => (coords v).1.den * (coords v).2.den) (2^L*2^L)
    (fun v _ => Nat.mul_le_mul (binaryPoint_reduced_bounds (h v)).2.1
      (binaryPoint_reduced_bounds (h v)).2.2.2)
  simpa only [commonDen,Finset.card_univ,Fintype.card_fin,←pow_add,←pow_mul,
    show (L+L)*N=2*N*L by ring] using hh

theorem clearCoordinate_bound {D H : ℕ} {q : ℚ} (h : q.num.natAbs ≤ H) :
    (clearCoordinate D q).natAbs ≤ H*D := by
  simp only [clearCoordinate,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul h (Nat.div_le_self _ _)

/-- The output magnitude is at most `2^((2N+1)L)`. Thus a magnitude
representation needs at most `(2N+1)L+1` binary digits. The bound is
inclusive, as is the original `BinaryPoint` certificate. -/
theorem integerCoordinates_bound {N L : ℕ} (coords : Fin N → Point)
    (h : ∀v, BinaryPoint L (coords v)) (v : Fin N) :
    (integerCoordinates coords v).1.natAbs ≤ 2^((2*N+1)*L) ∧
    (integerCoordinates coords v).2.natAbs ≤ 2^((2*N+1)*L) := by
  have hd := commonDen_bound coords h
  have hb := binaryPoint_reduced_bounds (h v)
  have hpow : 2^L * 2^(2*N*L) = (2:ℕ)^((2*N+1)*L) := by rw [←pow_add]; congr 1; ring
  constructor
  · exact (clearCoordinate_bound hb.1).trans ((Nat.mul_le_mul_left (2^L) hd).trans_eq hpow)
  · exact (clearCoordinate_bound hb.2.2.1).trans ((Nat.mul_le_mul_left (2^L) hd).trans_eq hpow)

theorem dilate_injective (s : ℚ) (hs : s ≠ 0) : Function.Injective (dilate s) := by
  intro p q he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  exact Prod.ext (mul_left_cancel₀ hs hx) (mul_left_cancel₀ hs hy)

theorem orient_dilate (s : ℚ) (a b c : Point) :
    orient (dilate s a) (dilate s b) (dilate s c) = s^2*orient a b c := by
  simp only [orient,dilate]
  ring

theorem properCross_dilate (s : ℚ) (hs : 0 < s) (a b c d : Point) :
    ProperCross (dilate s a) (dilate s b) (dilate s c) (dilate s d) ↔ ProperCross a b c d := by
  have hs4 : 0 < s^4 := pow_pos hs 4
  have ht (x y : ℚ) : (s^2*x)*(s^2*y)<0 ↔ x*y<0 := by
    rw [show (s^2*x)*(s^2*y)=s^4*(x*y) by ring]
    constructor <;> intro hh <;> nlinarith
  simp only [ProperCross,orient_dilate,ht]

theorem generalPosition_dilate (s : ℚ) (hs : 0 < s) (pts : Finset Point)
    (h : GeneralPosition pts) : GeneralPosition (pts.image (dilate s)) := by
  intro a ha b hb c hc hab hac hbc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  rw [orient_dilate]
  exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hs))
    (h x hx y hy z hz (fun he => hab (congrArg _ he))
      (fun he => hac (congrArg _ he)) (fun he => hbc (congrArg _ he)))

theorem generalPosition_dilate_iff (s : ℚ) (hs : 0 < s) (pts : Finset Point) :
    GeneralPosition (pts.image (dilate s)) ↔ GeneralPosition pts := by
  constructor
  · intro h a ha b hb c hc hab hac hbc
    have hi := dilate_injective s (ne_of_gt hs)
    have hh := h (dilate s a) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
      (dilate s b) (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
      (dilate s c) (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
      (fun he => hab (hi he)) (fun he => hac (hi he)) (fun he => hbc (hi he))
    rw [orient_dilate] at hh
    exact (mul_ne_zero_iff.mp hh).2
  · exact generalPosition_dilate s hs pts

theorem integerCoordinates_injective {N : ℕ} (coords : Fin N → Point)
    (h : Function.Injective coords) : Function.Injective (integerCoordinates coords) := by
  intro v w he
  have hcast := congrArg fromInt he
  rw [integerCoordinates_cast,integerCoordinates_cast] at hcast
  exact h (dilate_injective _ (by exact_mod_cast (ne_of_gt (commonDen_pos coords))) hcast)

theorem integerCoordinates_injective_iff {N : ℕ} (coords : Fin N → Point) :
    Function.Injective (integerCoordinates coords) ↔ Function.Injective coords := by
  constructor
  · intro h v w he
    exact h (by simp only [integerCoordinates,he])
  · exact integerCoordinates_injective coords

theorem integerCoordinates_generalPosition {N : ℕ} (coords : Fin N → Point)
    (h : GeneralPosition (Finset.univ.image coords)) :
    GeneralPosition (Finset.univ.image (fun v => fromInt (integerCoordinates coords v))) := by
  have hh := generalPosition_dilate (commonDen coords : ℚ)
    (by exact_mod_cast commonDen_pos coords) _ h
  simpa only [Finset.image_image,Function.comp_def,←integerCoordinates_cast] using hh

theorem integerCoordinates_generalPosition_iff {N : ℕ} (coords : Fin N → Point) :
    GeneralPosition (Finset.univ.image (fun v => fromInt (integerCoordinates coords v))) ↔
      GeneralPosition (Finset.univ.image coords) := by
  have hh := generalPosition_dilate_iff (commonDen coords : ℚ)
    (by exact_mod_cast commonDen_pos coords) (Finset.univ.image coords)
  simpa only [Finset.image_image,Function.comp_def,←integerCoordinates_cast] using hh

theorem integerCoordinates_properCross {N : ℕ} (coords : Fin N → Point) (a b c d : Fin N) :
    ProperCross (fromInt (integerCoordinates coords a)) (fromInt (integerCoordinates coords b))
      (fromInt (integerCoordinates coords c)) (fromInt (integerCoordinates coords d)) ↔
      ProperCross (coords a) (coords b) (coords c) (coords d) := by
  simp only [integerCoordinates_cast]
  exact properCross_dilate _ (by exact_mod_cast commonDen_pos coords) _ _ _ _

theorem integerCoordinates_integerProperCross {N : ℕ} (coords : Fin N → Point) (a b c d : Fin N) :
    Q4.CleanWire.properCross (integerCoordinates coords a) (integerCoordinates coords b)
      (integerCoordinates coords c) (integerCoordinates coords d) = true ↔
      ProperCross (coords a) (coords b) (coords c) (coords d) := by
  rw [←properCross_fromInt]
  exact integerCoordinates_properCross coords a b c d

theorem integerCoordinates_pairs {N : ℕ} (coords : Fin N → Point) :
    plainPairs (fun v => fromInt (integerCoordinates coords v)) = plainPairs coords := by
  classical
  apply Finset.filter_congr
  intro p _
  simp only [plainCross,integerCoordinates_properCross]

/-- Exact equality for every assignment of the entire complete-graph edge set. -/
theorem integerCoordinates_monoCount {N : ℕ} (coords : Fin N → Point) (chi : Inner N → Bool) :
    Q4.monoCount (plainPairs (fun v => fromInt (integerCoordinates coords v))).toList chi =
      Q4.monoCount (plainPairs coords).toList chi := by rw [integerCoordinates_pairs]

theorem integerCoordinates_energy {N : ℕ} (coords : Fin N → Point) (chi : Inner N → Bool) :
    plainEnergy (fun v => fromInt (integerCoordinates coords v)) chi = plainEnergy coords chi := by
  simp only [plainEnergy,integerCoordinates_monoCount]

theorem integerCoordinates_threshold {N : ℕ} (coords : Fin N → Point) (K : ℤ) :
    (∃chi : Inner N → Bool,
      (Q4.monoCount (plainPairs (fun v => fromInt (integerCoordinates coords v))).toList chi : ℤ) ≤ K) ↔
    (∃chi : Inner N → Bool, (Q4.monoCount (plainPairs coords).toList chi : ℤ) ≤ K) := by
  simp only [integerCoordinates_monoCount]

/-- Integer-coordinate version of the existing final reduction theorem.
The explicit known convex-optimum hypothesis and the same integer threshold
are retained. This is not a formal Turing-machine running-time claim. -/
theorem constructed_integer_maxcut_instance (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) (k : ℤ)
    (hconvex : ∀m, ConvexOptimum m (knownZ m)) :
    ∃(N : ℕ) (coords : Fin N → Q4.CleanWire.Point) (K : ℤ),
      N≤3*(2^4270*(n+1)^28)^5 ∧
      Function.Injective coords ∧
      GeneralPosition (Finset.univ.image (fun v => fromInt (coords v))) ∧
      (∀v, (coords v).1.natAbs ≤ 2^((6*(2^4270*(n+1)^28)^5+1)*(2^17*(2^4270*(n+1)^28)^10)) ∧
        (coords v).2.natAbs ≤ 2^((6*(2^4270*(n+1)^28)^5+1)*(2^17*(2^4270*(n+1)^28)^10))) ∧
      ((∃chi : Inner N → Bool,
        (Q4.monoCount (plainPairs (fun v => fromInt (coords v))).toList chi : ℤ)≤K) ↔
        ∃psi : Fin n→Bool, k≤(Q4.cutCount (SourceSelectedEdges.sourcePairs pi).toList psi:ℤ)) := by
  obtain ⟨N,coords,K,hN,hinj,hgp,hbit,hiff⟩ :=
    ConstructedReduction.constructed_maxcut_instance n hn pi k hconvex
  refine ⟨N,integerCoordinates coords,K,hN,integerCoordinates_injective coords hinj,
    integerCoordinates_generalPosition coords hgp,?_,?_⟩
  · intro v
    have hb := integerCoordinates_bound coords hbit v
    have he : (2*N+1)*(2^17*(2^4270*(n+1)^28)^10) ≤
        (6*(2^4270*(n+1)^28)^5+1)*(2^17*(2^4270*(n+1)^28)^10) :=
      Nat.mul_le_mul_right _ (by omega)
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) he
    exact ⟨hb.1.trans hp,hb.2.trans hp⟩
  · exact (integerCoordinates_threshold coords K).trans hiff

#print axioms commonDen
#print axioms clearCoordinate
#print axioms integerCoordinates
#print axioms dilate
#print axioms reduced_bounds
#print axioms binaryPoint_reduced_bounds
#print axioms commonDen_pos
#print axioms den_dvd_commonDen
#print axioms clearCoordinate_cast
#print axioms integerCoordinates_cast
#print axioms commonDen_bound
#print axioms clearCoordinate_bound
#print axioms integerCoordinates_bound
#print axioms dilate_injective
#print axioms orient_dilate
#print axioms properCross_dilate
#print axioms generalPosition_dilate
#print axioms generalPosition_dilate_iff
#print axioms integerCoordinates_injective
#print axioms integerCoordinates_injective_iff
#print axioms integerCoordinates_generalPosition
#print axioms integerCoordinates_generalPosition_iff
#print axioms integerCoordinates_properCross
#print axioms integerCoordinates_integerProperCross
#print axioms integerCoordinates_pairs
#print axioms integerCoordinates_monoCount
#print axioms integerCoordinates_energy
#print axioms integerCoordinates_threshold
#print axioms constructed_integer_maxcut_instance

end Q4.Candidate.IntegerCoordinates
