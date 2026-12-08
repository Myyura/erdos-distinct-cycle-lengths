import Q4.Candidate.ConstructionBitRecipeFields

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteClassEnergy
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProposedPalette
open scoped BigOperators

def paletteOnlyRun {O S : ℕ} (s : PointStore) (sites : List (Site S)) (e : Inner O) (c : Bool) : Run SignedWord :=
  innerSum O (fun f =>
    let p := paletteRead sites f
    charge (if p.result.1 then atomRun (B:=0) (P:=0) s (C e) (C f) c p.result.2 else zeroRun) p.steps)

theorem paletteOnlyRun_decode {O S : ℕ} (s : PointStore) (sites : List (Site S))
    (ys : Fin O→ℚ) (site : Fin O→Site S) (e : Inner O) (c : Bool)
    (hv : s.Valid (O:=O) (B:=0) (P:=0)) (hr : s.Realizes ys Fin.elim0 emptyPoints)
    (hs : SitesRealize sites site) :
    (paletteOnlyRun s sites e c).result.decode=RecipeFieldBridge.paletteOnly ys Fin.elim0 emptyPoints site e c := by
  simp only [paletteOnlyRun,innerSum_decode,charge_decode,paletteRead_correct sites site hs,
    RecipeFieldBridge.paletteOnly]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp [atomRun_decode s ys Fin.elim0 emptyPoints hv hr]

def paletteFieldRun {O S : ℕ} (s : PointStore) (sites : List (Site S)) (e : Inner O) : Run SignedWord :=
  subRun (paletteOnlyRun s sites e true) (paletteOnlyRun s sites e false)

theorem paletteFieldRun_decode {O S : ℕ} (s : PointStore) (sites : List (Site S))
    (ys : Fin O→ℚ) (site : Fin O→Site S) (e : Inner O)
    (hv : s.Valid (O:=O) (B:=0) (P:=0)) (hr : s.Realizes ys Fin.elim0 emptyPoints)
    (hs : SitesRealize sites site) :
    (paletteFieldRun s sites e).result.decode=globalField ys site e.val.1 e.val.2 := by
  simp only [paletteFieldRun,subRun_decode,paletteOnlyRun_decode s sites ys site e _ hv hr hs]
  exact RecipeFieldBridge.palette_difference _ _ _ _ _

def paletteOnlyBudget (N L : ℕ) : ℕ := innerBudget N (8*N+crossingBudget L+21)
theorem paletteOnlyRun_resources {O S : ℕ} (s : PointStore) (sites : List (Site S))
    (e : Inner O) (c : Bool) (N L : ℕ) (hO : O≤N) (hS : S≤N) (hs : s.length≤N)
    (ht : sites.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=0) (P:=0)) (hw : s.Width (O:=O) (B:=0) (P:=0) L) :
    Bounded (paletteOnlyRun s sites e c) (paletteOnlyBudget N L) := by
  apply innerSum_bounded O N _ hO
  intro f
  have hp := paletteRead_steps sites f
  apply (charge_bounded (K:=4*N+crossingBudget L+12) (T:=4*N+8) ?_ (hp.trans (by omega))).mono (by omega)
  split_ifs
  · constructor
    · exact (atomRun_width s _ _ _ _).trans (by omega)
    · exact (atomRun_steps s _ _ _ _ L hL hv hw).trans (by omega)
  · exact zeroRun_bounded.mono (by omega)

def paletteFieldBudget (N L : ℕ) : ℕ := joinBudget (paletteOnlyBudget N L+paletteOnlyBudget N L)
theorem paletteFieldRun_resources {O S : ℕ} (s : PointStore) (sites : List (Site S))
    (e : Inner O) (N L : ℕ) (hO : O≤N) (hS : S≤N) (hs : s.length≤N)
    (ht : sites.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=0) (P:=0)) (hw : s.Width (O:=O) (B:=0) (P:=0) L) :
    Bounded (paletteFieldRun s sites e) (paletteFieldBudget N L) :=
  subRun_bound2 (paletteOnlyRun_resources s sites e true N L hO hS hs ht hL hv hw)
    (paletteOnlyRun_resources s sites e false N L hO hS hs ht hL hv hw)

def slopeRun (base other : SignedWord) : Run Word :=
  let d := signedSub base other
  let n := ConstructionBitRecipe.naturalPart d.result
  ⟨n.result,d.steps+n.steps+2⟩
theorem slopeRun_value (base other : SignedWord) :
    value (slopeRun base other).result=(base.decode-other.decode).toNat := by
  simp only [slopeRun,ConstructionBitRecipe.naturalPart_value,signedSub_decode]
theorem slopeRun_resources (base other : SignedWord) (K : ℕ)
    (hb : base.width≤K) (ho : other.width≤K) :
    (slopeRun base other).result.length≤2*K+2 ∧ (slopeRun base other).steps≤100*(K+1) := by
  have hw := signedSub_width base other
  have ht := signedSub_steps base other
  have hn := ConstructionBitRecipe.naturalPart_length (signedSub base other).result
  have hs := ConstructionBitRecipe.naturalPart_steps (signedSub base other).result
  dsimp only [slopeRun]
  constructor <;> omega

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.paletteFieldRun_decode
#print axioms Q4.Candidate.ConstructionBitRecipeFields.paletteFieldRun_resources
#print axioms Q4.Candidate.ConstructionBitRecipeFields.slopeRun_value
#print axioms Q4.Candidate.ConstructionBitRecipeFields.slopeRun_resources
