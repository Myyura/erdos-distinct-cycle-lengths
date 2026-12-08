import Q4.Candidate.DecisionVerifierOperational

/-! Determinism of the rule-generated execution judgments, including the
transition count.  This prevents a second legal derivation from choosing an
unrelated result or an invented small runtime. -/
namespace Q4.Candidate.DecisionVerifier.Program.Operational
open Q4.Candidate Q4.Candidate.DecisionVerifier
open Q4.Candidate.DecisionVerifier.Program
open BinaryWordArithmetic

theorem Compare.deterministic {as bs : Word} {r s : Bool × Bool} {t u : ℕ}
    (hr : Compare as bs r t) (hs : Compare as bs s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | nil => cases hs; exact ⟨rfl,rfl⟩
  | left a as r t h ih =>
    cases hs with
    | left _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩
  | right b bs r t h ih =>
    cases hs with
    | right _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩
  | both a b as bs r t h ih =>
    cases hs with
    | both _ _ _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩

theorem Multiply.deterministic {as bs r s : Word} {t u : ℕ}
    (hr : Multiply as bs r t) (hs : Multiply as bs s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | nil => cases hs; exact ⟨rfl,rfl⟩
  | zero as bs r t h ih =>
    cases hs with
    | zero _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩
  | one as bs r z t v h ha ih =>
    cases hs with
    | one _ _ r' z' t' v' h' ha' =>
      obtain ⟨rfl,rfl⟩ := ih h'
      obtain ⟨rfl,rfl⟩ := ha.deterministic ha'
      exact ⟨rfl,rfl⟩

theorem Subtract.deterministic {x y r s : SignedWord} {t u : ℕ}
    (hr : Subtract x y r t) (hs : Subtract x y s u) : r=s ∧ t=u := by
  cases hr with
  | intro p n tp tn hp hn =>
    cases hs with
    | intro p' n' tp' tn' hp' hn' =>
      obtain ⟨rfl,rfl⟩ := hp.deterministic hp'
      obtain ⟨rfl,rfl⟩ := hn.deterministic hn'
      exact ⟨rfl,rfl⟩

theorem SignedMultiply.deterministic {x y r s : SignedWord} {t u : ℕ}
    (hr : SignedMultiply x y r t) (hs : SignedMultiply x y s u) : r=s ∧ t=u := by
  cases hr with
  | intro pp nn pn np p n tpp tnn tpn tnp tp tn hpp hnn hpn hnp hp hn =>
    cases hs with
    | intro pp' nn' pn' np' p' n' tpp' tnn' tpn' tnp' tp' tn' hpp' hnn' hpn' hnp' hp' hn' =>
      obtain ⟨rfl,rfl⟩ := hpp.deterministic hpp'
      obtain ⟨rfl,rfl⟩ := hnn.deterministic hnn'
      obtain ⟨rfl,rfl⟩ := hpn.deterministic hpn'
      obtain ⟨rfl,rfl⟩ := hnp.deterministic hnp'
      obtain ⟨rfl,rfl⟩ := hp.deterministic hp'
      obtain ⟨rfl,rfl⟩ := hn.deterministic hn'
      exact ⟨rfl,rfl⟩

theorem SignedCompare.deterministic {x y : SignedWord} {r s : Bool × Bool} {t u : ℕ}
    (hr : SignedCompare x y r t) (hs : SignedCompare x y s u) : r=s ∧ t=u := by
  cases hr with
  | intro p n r tp tn tc hp hn hc =>
    cases hs with
    | intro p' n' r' tp' tn' tc' hp' hn' hc' =>
      obtain ⟨rfl,rfl⟩ := hp.deterministic hp'
      obtain ⟨rfl,rfl⟩ := hn.deterministic hn'
      obtain ⟨rfl,rfl⟩ := hc.deterministic hc'
      exact ⟨rfl,rfl⟩

theorem Read.deterministic {α : Type*} {d : α} {as : List α} {i : ℕ} {r s : α} {t u : ℕ}
    (hr : Read d as i r t) (hs : Read d as i s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | nil => cases hs; exact ⟨rfl,rfl⟩
  | zero => cases hs; exact ⟨rfl,rfl⟩
  | succ a as i r t h ih =>
    cases hs with
    | succ _ _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩

theorem Length.deterministic {α : Type*} {as : List α} {r s t u : ℕ}
    (hr : Length as r t) (hs : Length as s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | nil => cases hs; exact ⟨rfl,rfl⟩
  | cons a as r t h ih =>
    cases hs with
    | cons _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩

theorem UnaryCompare.deterministic {i j : ℕ} {r s : Bool × Bool} {t u : ℕ}
    (hr : UnaryCompare i j r t) (hs : UnaryCompare i j s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | zero => cases hs; exact ⟨rfl,rfl⟩
  | left => cases hs; exact ⟨rfl,rfl⟩
  | right => cases hs; exact ⟨rfl,rfl⟩
  | both i j r t h ih =>
    cases hs with
    | both _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩

theorem Append.deterministic {as bs r s : Counter} {t u : ℕ}
    (hr : Append as bs r t) (hs : Append as bs s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | nil => cases hs; exact ⟨rfl,rfl⟩
  | cons a as bs r t h ih =>
    cases hs with
    | cons _ _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩

theorem ToWord.deterministic {as : Counter} {r s : Word} {t u : ℕ}
    (hr : ToWord as r t) (hs : ToWord as s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | nil => cases hs; exact ⟨rfl,rfl⟩
  | cons a as r z t v h ha ih =>
    cases hs with
    | cons _ _ r' z' t' v' h' ha' =>
      obtain ⟨rfl,rfl⟩ := ih h'
      obtain ⟨rfl,rfl⟩ := ha.deterministic ha'
      exact ⟨rfl,rfl⟩

theorem ReadColor.deterministic {c : Certificate} {i j : ℕ} {r s : Bool} {t u : ℕ}
    (hr : ReadColor c i j r t) (hs : ReadColor c i j s u) : r=s ∧ t=u := by
  cases hr with
  | intro row bit tr tc hrow hbit =>
    cases hs with
    | intro row' bit' tr' tc' hrow' hbit' =>
      obtain ⟨rfl,rfl⟩ := hrow.deterministic hrow'
      obtain ⟨rfl,rfl⟩ := hbit.deterministic hbit'
      exact ⟨rfl,rfl⟩

theorem IntEval.deterministic {x : WordInput} {e : Env} {p : IntExpr} {r s : SignedWord} {t u : ℕ}
    (hr : IntEval x e p r t) (hs : IntEval x e p s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | zero => cases hs; exact ⟨rfl,rfl⟩
  | num slot a p t h =>
    cases hs with
    | num _ _ p' t' h' => obtain ⟨rfl,rfl⟩ := h.deterministic h'; exact ⟨rfl,rfl⟩
  | den slot a p t h =>
    cases hs with
    | den _ _ p' t' h' => obtain ⟨rfl,rfl⟩ := h.deterministic h'; exact ⟨rfl,rfl⟩
  | sub l r a b z ta tb tz hl hr hop ihl ihr =>
    cases hs with
    | sub _ _ a' b' z' ta' tb' tz' hl' hr' hop' =>
      obtain ⟨rfl,rfl⟩ := ihl hl'
      obtain ⟨rfl,rfl⟩ := ihr hr'
      obtain ⟨rfl,rfl⟩ := hop.deterministic hop'
      exact ⟨rfl,rfl⟩
  | mul l r a b z ta tb tz hl hr hop ihl ihr =>
    cases hs with
    | mul _ _ a' b' z' ta' tb' tz' hl' hr' hop' =>
      obtain ⟨rfl,rfl⟩ := ihl hl'
      obtain ⟨rfl,rfl⟩ := ihr hr'
      obtain ⟨rfl,rfl⟩ := hop.deterministic hop'
      exact ⟨rfl,rfl⟩

theorem BoolEval.deterministic {x : WordInput} {c : Certificate} {e : Env} {p : BoolExpr} {r s : Bool} {t u : ℕ}
    (hr : BoolEval x c e p r t) (hs : BoolEval x c e p s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | indexEq a b r t h =>
    cases hs with
    | indexEq _ _ r' t' h' => obtain ⟨rfl,rfl⟩ := h.deterministic h'; exact ⟨rfl,rfl⟩
  | indexLt a b r t h =>
    cases hs with
    | indexLt _ _ r' t' h' => obtain ⟨rfl,rfl⟩ := h.deterministic h'; exact ⟨rfl,rfl⟩
  | intZero q v r t u h hop =>
    cases hs with
    | intZero _ v' r' t' u' h' hop' =>
      obtain ⟨rfl,rfl⟩ := h.deterministic h'
      obtain ⟨rfl,rfl⟩ := hop.deterministic hop'
      exact ⟨rfl,rfl⟩
  | intNeg q v r t u h hop =>
    cases hs with
    | intNeg _ v' r' t' u' h' hop' =>
      obtain ⟨rfl,rfl⟩ := h.deterministic h'
      obtain ⟨rfl,rfl⟩ := hop.deterministic hop'
      exact ⟨rfl,rfl⟩
  | colorEq a b c d r s t u hr hs =>
    cases ‹BoolEval _ _ _ (.colorEq _ _ _ _) _ _› with
    | colorEq _ _ _ _ r' s' t' u' hr' hs' =>
      obtain ⟨rfl,rfl⟩ := hr.deterministic hr'
      obtain ⟨rfl,rfl⟩ := hs.deterministic hs'
      exact ⟨rfl,rfl⟩
  | and a b r s t u ha hb iha ihb =>
    cases ‹BoolEval _ _ _ (.and _ _) _ _› with
    | and _ _ r' s' t' u' ha' hb' =>
      obtain ⟨rfl,rfl⟩ := iha ha'
      obtain ⟨rfl,rfl⟩ := ihb hb'
      exact ⟨rfl,rfl⟩
  | or a b r s t u ha hb iha ihb =>
    cases ‹BoolEval _ _ _ (.or _ _) _ _› with
    | or _ _ r' s' t' u' ha' hb' =>
      obtain ⟨rfl,rfl⟩ := iha ha'
      obtain ⟨rfl,rfl⟩ := ihb hb'
      exact ⟨rfl,rfl⟩
  | not a r t ha iha =>
    cases hs with
    | not _ r' t' ha' => obtain ⟨rfl,rfl⟩ := iha ha'; exact ⟨rfl,rfl⟩

/-- Generic loop rules are deterministic when their explicitly supplied body
judgment is deterministic; actual Execute rules only supply BoolEval families. -/
theorem ForAll.deterministic {body : ℕ → Bool → ℕ → Prop}
    (hd : ∀n, ∀{r s : Bool} {t u : ℕ}, body n r t → body n s u → r=s ∧ t=u)
    {N : ℕ} {r s : Bool} {t u : ℕ} (hr : ForAll body N r t) (hs : ForAll body N s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | zero => cases hs; exact ⟨rfl,rfl⟩
  | succ n a b ta tb ht hh ih =>
    cases hs with
    | succ _ a' b' ta' tb' ht' hh' =>
      obtain ⟨rfl,rfl⟩ := ih ht'
      obtain ⟨rfl,rfl⟩ := hd n hh hh'
      exact ⟨rfl,rfl⟩

theorem ForSum.deterministic {body : ℕ → Counter → ℕ → Prop}
    (hd : ∀n, ∀{r s : Counter} {t u : ℕ}, body n r t → body n s u → r=s ∧ t=u)
    {N : ℕ} {r s : Counter} {t u : ℕ} (hr : ForSum body N r t) (hs : ForSum body N s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | zero => cases hs; exact ⟨rfl,rfl⟩
  | succ n a b r ta tb tr ht hh ha ih =>
    cases hs with
    | succ _ a' b' r' ta' tb' tr' ht' hh' ha' =>
      obtain ⟨rfl,rfl⟩ := ih ht'
      obtain ⟨rfl,rfl⟩ := hd n hh hh'
      obtain ⟨rfl,rfl⟩ := ha.deterministic ha'
      exact ⟨rfl,rfl⟩

theorem ForList.deterministic {α : Type*} {body : α → Bool → ℕ → Prop}
    (hd : ∀a, ∀{r s : Bool} {t u : ℕ}, body a r t → body a s u → r=s ∧ t=u)
    {as : List α} {r s : Bool} {t u : ℕ} (hr : ForList body as r t) (hs : ForList body as s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | nil => cases hs; exact ⟨rfl,rfl⟩
  | cons a as r z tr tz hh ht ih =>
    cases hs with
    | cons _ _ r' z' tr' tz' hh' ht' =>
      obtain ⟨rfl,rfl⟩ := hd a hh hh'
      obtain ⟨rfl,rfl⟩ := ih ht'
      exact ⟨rfl,rfl⟩

theorem ShapeRow.deterministic {N : ℕ} {row : List Bool} {r s : Bool} {t u : ℕ}
    (hr : ShapeRow N row r t) (hs : ShapeRow N row s u) : r=s ∧ t=u := by
  cases hr with
  | intro n r t u hl hc =>
    cases hs with
    | intro n' r' t' u' hl' hc' =>
      obtain ⟨rfl,rfl⟩ := hl.deterministic hl'
      obtain ⟨rfl,rfl⟩ := hc.deterministic hc'
      exact ⟨rfl,rfl⟩

theorem Shape.deterministic {N : ℕ} {cert : Certificate} {r s : Bool} {t u : ℕ}
    (hr : Shape N cert r t) (hs : Shape N cert s u) : r=s ∧ t=u := by
  cases hr with
  | intro n r rows tl tc tr hl hc hrows =>
    cases hs with
    | intro n' r' rows' tl' tc' tr' hl' hc' hrows' =>
      obtain ⟨rfl,rfl⟩ := hl.deterministic hl'
      obtain ⟨rfl,rfl⟩ := hc.deterministic hc'
      obtain ⟨rfl,rfl⟩ := ForList.deterministic (fun row => ShapeRow.deterministic (N:=N) (row:=row)) hrows hrows'
      exact ⟨rfl,rfl⟩

theorem CountLeaf.deterministic {x : WordInput} {c : Certificate} {b : BoolExpr} {e : Env}
    {r s : Counter} {t u : ℕ} (hr : CountLeaf x c b e r t) (hs : CountLeaf x c b e s u) : r=s ∧ t=u := by
  cases hr with
  | intro r t h =>
    cases hs with
    | intro r' t' h' => obtain ⟨rfl,rfl⟩ := h.deterministic h'; exact ⟨rfl,rfl⟩

theorem Threshold.deterministic {as : Counter} {threshold : SignedWord} {r s : Bool} {t u : ℕ}
    (hr : Threshold as threshold r t) (hs : Threshold as threshold s u) : r=s ∧ t=u := by
  cases hr with
  | intro a v r ta tv tr ha hv hc =>
    cases hs with
    | intro a' v' r' ta' tv' tr' ha' hv' hc' =>
      obtain ⟨rfl,rfl⟩ := ha.deterministic ha'
      obtain ⟨rfl,rfl⟩ := hv.deterministic hv'
      obtain ⟨rfl,rfl⟩ := hc.deterministic hc'
      exact ⟨rfl,rfl⟩

theorem DenominatorPoint.deterministic {p : WordPoint} {r s : Bool} {t u : ℕ}
    (hr : DenominatorPoint p r t) (hs : DenominatorPoint p s u) : r=s ∧ t=u := by
  cases hr with
  | intro a b ta tb ha hb =>
    cases hs with
    | intro a' b' ta' tb' ha' hb' =>
      obtain ⟨rfl,rfl⟩ := ha.deterministic ha'
      obtain ⟨rfl,rfl⟩ := hb.deterministic hb'
      exact ⟨rfl,rfl⟩

theorem Execute.deterministic {x : WordInput} {cert : Certificate} {N : ℕ} {p : Code} {r s : Bool} {t u : ℕ}
    (hr : Execute x cert N p r t) (hs : Execute x cert N p s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | shape r t h => cases hs with
    | shape r' t' h' => exact h.deterministic h'
  | pairs b r t h => cases hs with
    | pairs _ r' t' h' =>
      refine ForAll.deterministic ?_ h h'
      intro i r s t u hr hs
      refine ForAll.deterministic ?_ hr hs
      intro j r s t u hr hs
      exact hr.deterministic hs
  | triples b r t h => cases hs with
    | triples _ r' t' h' =>
      refine ForAll.deterministic ?_ h h'
      intro i r s t u hr hs
      refine ForAll.deterministic ?_ hr hs
      intro j r s t u hr hs
      refine ForAll.deterministic ?_ hr hs
      intro k r s t u hr hs
      exact hr.deterministic hs
  | quadruples b as r t u h ht => cases hs with
    | quadruples _ as' r' t' u' h' ht' =>
      have hd : as=as' ∧ t=t' := by
        refine ForSum.deterministic ?_ h h'
        intro i r s t u hr hs
        refine ForSum.deterministic ?_ hr hs
        intro j r s t u hr hs
        refine ForSum.deterministic ?_ hr hs
        intro k r s t u hr hs
        refine ForSum.deterministic ?_ hr hs
        intro l r s t u hr hs
        exact hr.deterministic hs
      obtain ⟨rfl,rfl⟩ := hd
      obtain ⟨rfl,rfl⟩ := ht.deterministic ht'
      exact ⟨rfl,rfl⟩
  | and a b r z tr tz ha hb iha ihb => cases hs with
    | and _ _ r' z' tr' tz' ha' hb' =>
      obtain ⟨rfl,rfl⟩ := iha ha'
      obtain ⟨rfl,rfl⟩ := ihb hb'
      exact ⟨rfl,rfl⟩

theorem Verifies.deterministic {x : WordInput} {c : Certificate} {r s : Bool} {t u : ℕ}
    (hr : Verifies x c r t) (hs : Verifies x c s u) : r=s ∧ t=u := by
  cases hr with
  | intro N tn a b ta tb hn ha hb =>
    cases hs with
    | intro N' tn' a' b' ta' tb' hn' ha' hb' =>
      obtain ⟨rfl,rfl⟩ := hn.deterministic hn'
      obtain ⟨rfl,rfl⟩ := ForList.deterministic (fun p => DenominatorPoint.deterministic (p:=p)) ha ha'
      obtain ⟨rfl,rfl⟩ := hb.deterministic hb'
      exact ⟨rfl,rfl⟩

/-- Every operational derivation, not only the one produced by the executable
interpreter, has exactly its Boolean answer and its generated step count. -/
theorem verifies_iff_run (x : WordInput) (c : Certificate) (r : Bool) (t : ℕ) :
    Verifies x c r t ↔ r=(wordVerifier x c).value ∧ t=(wordVerifier x c).steps := by
  constructor
  · intro h
    exact h.deterministic (verifier_operational x c)
  · rintro ⟨rfl,rfl⟩
    exact verifier_operational x c

theorem every_execution_correct_and_bounded {x : WordInput} {c : Certificate} {r : Bool} {t : ℕ}
    (h : Verifies x c r t) :
    (r=true ↔ x.raw.Valid ∧ verify x.raw.decode c=true) ∧
      t ≤ verifierTimeConstant*(x.bits+certificateEncodingBits c+1)^8 := by
  obtain ⟨rfl,rfl⟩ := (verifies_iff_run x c r t).mp h
  exact ⟨wordVerifier_correct x c,wordVerifier_steps x c⟩

/-- The original encoded Q4 language has a polynomially bounded accepting
operational derivation iff it has a yes-witness.  The model is the explicit
finite Boolean/list program above; no general-machine simulation is asserted. -/
theorem q4_operational_certificate (x : WordInput) :
    Q4WordLanguage x ↔ ∃c : Certificate, ∃t : ℕ,
      certificateEncodingBits c ≤ (x.bits+1)^2 ∧ Verifies x c true t ∧
      t ≤ (256*verifierTimeConstant)*(x.bits+1)^16 := by
  rw [bounded_word_witness]
  constructor
  · rintro ⟨c,hc,hv⟩
    refine ⟨c,(wordVerifier x c).steps,hc,?_,bounded_word_runtime x c hc⟩
    simpa only [hv] using verifier_operational x c
  · rintro ⟨c,t,hc,hop,_⟩
    exact ⟨c,hc,((verifies_iff_run x c true t).mp hop).1.symm⟩

end Q4.Candidate.DecisionVerifier.Program.Operational

#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.IntEval.deterministic
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.BoolEval.deterministic

#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.Execute.deterministic
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.Verifies.deterministic
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.verifies_iff_run
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.every_execution_correct_and_bounded
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.q4_operational_certificate
