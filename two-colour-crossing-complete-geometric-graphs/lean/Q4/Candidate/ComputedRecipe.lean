import Q4.Candidate.ActualRecipe
import Q4.Candidate.ComputedBackground

/-! Executable rational response weights and the exact four-family recipe.
The algorithm takes actual rational geometry data; its proofs identify the
computed results with the previously defined real/classical specification. -/
namespace Q4.Candidate.ComputedRecipe
open Q4.Candidate.ConvexSeparation Q4.Candidate.DoubleCapGrid
open Q4.Candidate.ProgramCount Q4.Candidate.ProgramCatalog
open Q4.Candidate.RankSoftRows
open scoped BigOperators

instance properCrossDecidable (a b c d : Point) : Decidable (ProperCross a b c d) := by
  unfold ProperCross
  infer_instance

def spin {B O : ℕ} (p : Fin B × Fin O) : ℤ :=
  if ComputedBackground.canonical p then 1 else -1

theorem spin_eq {B O : ℕ} (p : Fin B × Fin O) : spin p = VirtualColumnField.spin p := by
  simp only [spin,ComputedBackground.canonical_eq,CanonicalField.phase,
    Bool.false_eq_true,ite_false,VirtualColumnField.spin]

/-- Exactly `B*O` rational proper-crossing tests for one row. -/
def pointField {B O : ℕ} (ys : Fin O → ℚ) (p : Point) (k : Fin B) : ℤ :=
  ∑ j : Fin O, ∑ i : Fin B,
    if ProperCross p (frame (frameParameter B k)) (original (ys j)) (frame (frameParameter B i))
    then spin (i,j) else 0

theorem pointField_eq {B O : ℕ} (ys : Fin O → ℚ) (p : Point) (k : Fin B) :
    pointField ys p k = RankSoftRows.pointField VirtualColumnField.spin ys p k := by
  simp only [pointField,RankSoftRows.pointField,RankSoftRows.pointColumn,spin_eq]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

def response {B O : ℕ} (ys : Fin O → ℚ) (p : Point) (k : Fin B) : Bool :=
  decide (pointField ys p k < 0)

theorem response_eq {B O : ℕ} (ys : Fin O → ℚ) (p : Point) (k : Fin B) :
    response ys p k = RankResponse.response ys p k := by
  simp only [response,pointField_eq,RankResponse.response]

def totalWeight {B O : ℕ} (ys : Fin O → ℚ) (p : Point) : ℤ :=
  ∑ k : Fin B, if response ys p k then 1 else -1

theorem totalWeight_eq {B O : ℕ} (ys : Fin O → ℚ) (p : Point) :
    totalWeight (B:=B) ys p = RankResponse.totalWeight (B:=B) ys p := by
  simp only [totalWeight,response_eq,RankResponse.totalWeight,RankResponse.responseSpin]

def leftPoint {B O cut : ℕ} (d : LeftGeometry B O cut) : Point :=
  RankGap.leftRank d.a d.b d.tau d.w d.mu d.ell

def rightPoint {B O cut : ℕ} (d : RightGeometry B O cut) : Point :=
  RankGap.rightRank d.a d.b d.tau d.w d.mu d.ell

theorem leftPoint_eq {B O cut : ℕ} (d : LeftGeometry B O cut) :
    leftPoint d = RankSoftRows.leftPoint d := rfl

theorem rightPoint_eq {B O cut : ℕ} (d : RightGeometry B O cut) :
    rightPoint d = RankSoftRows.rightPoint d := rfl

theorem ordinary_response_eq {B O r : ℕ} (d : OrdinaryResponse.Geometry B O r) (k : Fin B) :
    response d.ys (ordinary d.a d.mu) k = OrdinaryResponse.response d k := by
  have he : pointField d.ys (ordinary d.a d.mu) k =
      VirtualColumnField.ordinaryField VirtualColumnField.spin d.ys d.a d.mu k := by
    simp only [pointField,VirtualColumnField.ordinaryField,VirtualColumnField.ordinaryColumn,spin_eq]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  simp only [response,OrdinaryResponse.response,OrdinaryResponse.actualField,he]
  congr 1
  apply propext
  exact_mod_cast (Iff.rfl : VirtualColumnField.ordinaryField VirtualColumnField.spin d.ys d.a d.mu k < 0 ↔ _)

def ordinaryCoefficient {B O r : ℕ} (d : OrdinaryResponse.Geometry B O r) (c b : ℚ) : ℤ :=
  ∑ k : Fin B, if ProperCross (ordinary d.a d.mu) (frame (frameParameter B k))
    (original c) (original b) then (if response d.ys (ordinary d.a d.mu) k then 1 else -1) else 0

theorem ordinaryCoefficient_eq {B O r : ℕ} (d : OrdinaryResponse.Geometry B O r) (c b : ℚ) :
    ordinaryCoefficient d c b = OrdinaryCoreField.coreCoefficient d c b := by
  simp only [ordinaryCoefficient,OrdinaryCoreField.coreCoefficient,ordinary_response_eq]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> rfl

def rankLeftWeight {S gaps B O : ℕ} (g : Geometries S gaps B O) (j : Fin S) (i : ℕ) : ℕ :=
  if hi : i<gaps then (totalWeight (B:=B) (g.rankLeft j ⟨i,hi⟩).2.ys
    (leftPoint (g.rankLeft j ⟨i,hi⟩).2)).toNat else 0

def rankRightWeight {S gaps B O : ℕ} (g : Geometries S gaps B O) (j : Fin S) (i : ℕ) : ℕ :=
  if hi : i<gaps then (-totalWeight (B:=B) (g.rankRight j ⟨i,hi⟩).2.ys
    (rightPoint (g.rankRight j ⟨i,hi⟩).2)).toNat else 0

theorem rankLeftWeight_eq {S gaps B O : ℕ} (g : Geometries S gaps B O) (j : Fin S) :
    rankLeftWeight g j = ActualRecipe.rankLeftWeight g j := by
  funext i
  simp only [rankLeftWeight,ActualRecipe.rankLeftWeight,totalWeight_eq,leftPoint_eq]

theorem rankRightWeight_eq {S gaps B O : ℕ} (g : Geometries S gaps B O) (j : Fin S) :
    rankRightWeight g j = ActualRecipe.rankRightWeight g j := by
  funext i
  simp only [rankRightWeight,ActualRecipe.rankRightWeight,totalWeight_eq,rightPoint_eq]

/-- One recursive call per gap. The cumulative value and all multiplicities
are retained together; constructing the list by append costs at most quadratic
list traversal, without re-evaluating previous weights. -/
def rankScan (slope : ℕ) (weight : ℕ → ℕ) : ℕ → ℕ × List ℕ
  | 0 => (0,[])
  | n+1 =>
    let old := rankScan slope weight n
    let w := weight n
    let count := RankCorrection.copiesNeeded old.1 (slope*(n+1)) w
    (old.1+w*count,old.2++[count])

theorem rankScan_eq (slope : ℕ) (weight : ℕ → ℕ) (n : ℕ) :
    rankScan slope weight n = (RankCorrection.cumulative slope weight n,
      (List.range n).map (RankCorrection.multiplicity slope weight)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rankScan,ih,RankCorrection.cumulative,RankCorrection.stepValue,
      List.range_succ,List.map_append,List.map_singleton,RankCorrection.multiplicity]

def cumulative (slope : ℕ) (weight : ℕ → ℕ) (n : ℕ) : ℕ := (rankScan slope weight n).1

theorem cumulative_eq (slope : ℕ) (weight : ℕ → ℕ) (n : ℕ) :
    cumulative slope weight n = RankCorrection.cumulative slope weight n := by
  simp only [cumulative,rankScan_eq]

theorem rankScan_length (slope : ℕ) (weight : ℕ → ℕ) (n : ℕ) :
    (rankScan slope weight n).2.length = n := by
  simp only [rankScan_eq,List.length_map,List.length_range]

def ordinaryLeftWeight {S W D B : ℕ} (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (j : Fin S) : ℤ :=
  ordinaryCoefficient (g.ordinaryLeft j).2
    (g.ys (ProposedPalette.earlyEndpoint S W D pi j ⟨0,hW⟩))
    (g.ys (ProposedPalette.lateEndpoint S W D pi j ⟨0,hW⟩))

def ordinaryRightWeight {S W D B : ℕ} (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (j : Fin S) : ℤ :=
  -ordinaryCoefficient (g.ordinaryRight j).2
    (g.ys (ProposedPalette.lateEndpoint S W D pi j ⟨0,hW⟩))
    (g.ys (ProposedPalette.earlyEndpoint S W D pi j ⟨0,hW⟩))

theorem ordinaryLeftWeight_eq {S W D B : ℕ} (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (j : Fin S) :
    ordinaryLeftWeight hW pi g j = ActualRecipe.ordinaryLeftWeight hW pi g j := by
  simp only [ordinaryLeftWeight,ActualRecipe.ordinaryLeftWeight,ordinaryCoefficient_eq]

theorem ordinaryRightWeight_eq {S W D B : ℕ} (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (j : Fin S) :
    ordinaryRightWeight hW pi g j = ActualRecipe.ordinaryRightWeight hW pi g j := by
  simp only [ordinaryRightWeight,ActualRecipe.ordinaryRightWeight,ordinaryCoefficient_eq]

/-- All data fields are evaluated by rational/integer finite arithmetic. -/
def recipe {S W D B : ℕ} (A T : ℤ) (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) : Recipe S where
  A := A
  T := T
  offset j := (ActualRecipe.beta hW pi g.ys j:ℚ)-cumulative
    (ActualRecipe.rightSlope S W D hW pi j) (rankRightWeight g j) (W-1)
  ordinaryLeftWeight j := ordinaryLeftWeight hW pi g j
  ordinaryRightWeight j := ordinaryRightWeight hW pi g j
  leftSlope j := ActualRecipe.leftSlope S W D hW pi j
  rightSlope j := ActualRecipe.rightSlope S W D hW pi j
  leftWeight j := rankLeftWeight g j
  rightWeight j := rankRightWeight g j

/-- Structural equality proves every field of the executable recipe agrees
with the actual recipe, including the cumulative offset and all gap weights. -/
theorem recipe_eq {S W D B : ℕ} (A T : ℤ) (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) :
    recipe A T hW pi g = ActualRecipe.recipe A T hW pi g := by
  simp only [recipe,ActualRecipe.recipe,cumulative_eq,ordinaryLeftWeight_eq,
    ordinaryRightWeight_eq,rankLeftWeight_eq,rankRightWeight_eq]

/-- Explicit dependent enumeration, using input lists rather than choice. -/
def sigmaList {α : Type*} {β : α → Type*} (xs : List α) (ys : ∀a, List (β a)) :
    List (Sigma β) := xs.flatMap (fun a => (ys a).map (Sigma.mk a))

theorem sigmaList_complete {α : Type*} {β : α → Type*} (xs : List α) (ys : ∀a, List (β a))
    (hx : ∀a, a∈xs) (hy : ∀a b, b∈ys a) (z : Sigma β) : z∈sigmaList xs ys := by
  obtain ⟨a,b⟩ := z
  exact List.mem_flatMap.mpr ⟨a,hx a,List.mem_map.mpr ⟨b,hy a b,rfl⟩⟩

theorem sigmaList_nodup {α : Type*} {β : α → Type*} (xs : List α) (ys : ∀a, List (β a))
    (hx : xs.Nodup) (hy : ∀a, (ys a).Nodup) : (sigmaList xs ys).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact List.Nodup.map (by intro b c h; simpa using h) (hy a)
  · apply hx.imp
    intro a b hab z hz hz'
    obtain ⟨c,_,hc⟩ := List.mem_map.mp hz
    obtain ⟨d,_,hd⟩ := List.mem_map.mp hz'
    exact hab (congrArg Sigma.fst (hc.trans hd.symm))

def sumList {α β : Type*} (xs : List α) (ys : List β) : List (α ⊕ β) :=
  xs.map Sum.inl ++ ys.map Sum.inr

theorem sumList_complete {α β : Type*} (xs : List α) (ys : List β)
    (hx : ∀a, a∈xs) (hy : ∀b, b∈ys) (z : α ⊕ β) : z∈sumList xs ys := by
  cases z with
  | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,hx a,rfl⟩)
  | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b,hy b,rfl⟩)

theorem sumList_nodup {α β : Type*} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) : (sumList xs ys).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Nodup.map Sum.inl_injective hx,List.Nodup.map Sum.inr_injective hy,?_⟩
  intro a ha b hb he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  cases he

theorem rankScan_get (slope : ℕ) (weight : ℕ → ℕ) {n : ℕ} (g : Fin n) :
    ((rankScan slope weight n).2[g.val]?).getD 0 = RankCorrection.multiplicity slope weight g.val := by
  rw [rankScan_eq]
  simp [g.isLt]

/-- The multiplicities are scanned once and retained while emitting all
rank-copy labels. The casts change only proofs of index bounds. -/
def rankLabels (slope : ℕ) (weight : ℕ → ℕ) (n : ℕ) :
    List (Σ g : Fin n, Fin (RankCorrection.multiplicity slope weight g.val)) :=
  let counts := (rankScan slope weight n).2
  sigmaList (List.finRange n) (fun g =>
    (List.finRange ((counts[g.val]?).getD 0)).map (Fin.cast (rankScan_get slope weight g)))

theorem finRange_cast {m n : ℕ} (h : m=n) :
    (List.finRange m).map (Fin.cast h) = List.finRange n := by
  subst n
  simp

theorem rankLabels_eq (slope : ℕ) (weight : ℕ → ℕ) (n : ℕ) :
    rankLabels slope weight n = sigmaList (List.finRange n)
      (fun g => List.finRange (RankCorrection.multiplicity slope weight g.val)) := by
  simp only [rankLabels,finRange_cast]

/-- A deterministic enumeration of every ordinary/rank copy label. -/
def labels {S : ℕ} (d : Recipe S) (gaps : ℕ) : List (Label d gaps) :=
  sumList (sigmaList (List.finRange S) (fun j => List.finRange (ordinaryLeft d j)))
    (sumList (sigmaList (List.finRange S) (fun j => List.finRange (ordinaryRight d j)))
      (sumList
        (sigmaList (List.finRange S) (fun j => rankLabels (d.leftSlope j) (d.leftWeight j) gaps))
        (sigmaList (List.finRange S) (fun j => rankLabels (d.rightSlope j) (d.rightWeight j) gaps))))

theorem labels_complete {S : ℕ} (d : Recipe S) (gaps : ℕ) (z : Label d gaps) :
    z∈labels d gaps := by
  unfold labels
  simp only [rankLabels_eq]
  apply sumList_complete
  · apply sigmaList_complete <;> intros <;> simp
  · apply sumList_complete
    · apply sigmaList_complete <;> intros <;> simp
    · apply sumList_complete <;> apply sigmaList_complete
      all_goals intros
      all_goals first | simp | apply sigmaList_complete <;> intros <;> simp

theorem labels_nodup {S : ℕ} (d : Recipe S) (gaps : ℕ) : (labels d gaps).Nodup := by
  unfold labels
  simp only [rankLabels_eq]
  apply sumList_nodup
  · apply sigmaList_nodup <;> intros <;> exact List.nodup_finRange _
  · apply sumList_nodup
    · apply sigmaList_nodup <;> intros <;> exact List.nodup_finRange _
    · apply sumList_nodup <;> apply sigmaList_nodup
      all_goals first | exact List.nodup_finRange _ | intro j
      all_goals apply sigmaList_nodup <;> intros <;> exact List.nodup_finRange _

theorem labels_length {S : ℕ} (d : Recipe S) (gaps : ℕ) :
    (labels d gaps).length = Fintype.card (Label d gaps) := by
  classical
  have he : (labels d gaps).toFinset = Finset.univ := by
    ext z
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact labels_complete d gaps z
  rw [←List.toFinset_card_of_nodup (labels_nodup d gaps),he,Finset.card_univ]

#print axioms spin_eq
#print axioms pointField_eq
#print axioms response_eq
#print axioms totalWeight_eq
#print axioms leftPoint_eq
#print axioms rightPoint_eq
#print axioms ordinary_response_eq
#print axioms ordinaryCoefficient_eq
#print axioms rankLeftWeight_eq
#print axioms rankRightWeight_eq
#print axioms rankScan_eq
#print axioms cumulative_eq
#print axioms rankScan_length
#print axioms ordinaryLeftWeight_eq
#print axioms ordinaryRightWeight_eq
#print axioms recipe_eq
#print axioms sigmaList_complete
#print axioms sigmaList_nodup
#print axioms sumList_complete
#print axioms sumList_nodup
#print axioms rankScan_get
#print axioms finRange_cast
#print axioms rankLabels_eq
#print axioms labels_complete
#print axioms labels_nodup
#print axioms labels_length

end Q4.Candidate.ComputedRecipe
