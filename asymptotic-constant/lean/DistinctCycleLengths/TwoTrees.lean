module

public import DistinctCycleLengths.EvenCircuits

/-! The two-copy operation in the structural decomposition. -/
@[expose] public section
namespace DistinctCycleLengths.TwoTrees
open Finset
open DistinctCycleLengths.Mesh.EarCount DistinctCycleLengths.Mesh.Subdivision
open scoped BigOperators symmDiff

variable {A V I : Type*} {B W : I → Type*}
abbrev Private (W : I → Type*) := (i : I) × W i
abbrev External (W : Type*) := Bool ⊕ W
abbrev InV (V : Type*) (W : I → Type*) := (Bool × V) ⊕ Private W
abbrev OutV (V : Type*) (W : I → Type*) := Option V ⊕ Private W
abbrev InE (A : Type*) (B : I → Type*) := (A ⊕ A) ⊕ Private B
abbrev OutE (A : Type*) (B : I → Type*) := A ⊕ Private B

def onEnds (f : V → A) (p : V × V) := (f p.1, f p.2)

def inPort (site : I → V) (i : I) : External (W i) → InV V W
  | .inl b => .inl (b,site i)
  | .inr w => .inr ⟨i,w⟩

def outPort (site : I → V) (i : I) : External (W i) → OutV V W
  | .inl false => .inl (some (site i))
  | .inl true => .inl none
  | .inr w => .inr ⟨i,w⟩

variable (tree : A → V × V) (site : I → V)
variable (station : (i : I) → B i → External (W i) × External (W i))

/-- Two disjoint labelled copies of the tree and private two-terminal stations. -/
def original : InE A B → InV V W × InV V W
  | .inl (.inl a) => onEnds (fun v => .inl (false,v)) (tree a)
  | .inl (.inr a) => onEnds (fun v => .inl (true,v)) (tree a)
  | .inr ⟨i,b⟩ => onEnds (inPort site i) (station i b)

/-- Collapse the true copy of the tree to the hub. -/
def collapsed : OutE A B → OutV V W × OutV V W
  | .inl a => onEnds (fun v => .inl (some v)) (tree a)
  | .inr ⟨i,b⟩ => onEnds (outPort site i) (station i b)

def lifted (s : Finset (OutE A B)) : Finset (InE A B) :=
  (s.toLeft.disjSum s.toLeft).disjSum s.toRight

def projected (s : Finset (InE A B)) : Finset (OutE A B) :=
  s.toLeft.toLeft.disjSum s.toRight

@[simp] theorem projected_lifted (s : Finset (OutE A B)) : projected (lifted s) = s := by
  simp [projected,lifted,toLeft_disjSum_toRight]

theorem lifted_injective : Function.Injective (@lifted A I B) :=
  fun _ _ h => by simpa using congrArg projected h

private theorem moment_out (T : Finset A) (S : Finset (Private B)) (x : OutV V W → ZMod 2) :
    moment (collapsed tree site station) (T.disjSum S) x =
      moment tree T (fun v => x (.inl (some v))) +
      ∑ e ∈ S, (x (outPort site e.1 (station e.1 e.2).1) + x (outPort site e.1 (station e.1 e.2).2)) := by
  simp [moment, Finset.sum_disjSum,collapsed,onEnds]

private theorem moment_in (L R : Finset A) (S : Finset (Private B)) (x : InV V W → ZMod 2) :
    moment (original tree site station) ((L.disjSum R).disjSum S) x =
      (moment tree L (fun v => x (.inl (false,v))) + moment tree R (fun v => x (.inl (true,v)))) +
      ∑ e ∈ S, (x (inPort site e.1 (station e.1 e.2).1) + x (inPort site e.1 (station e.1 e.2).2)) := by
  simp [moment,Finset.sum_disjSum,original,onEnds]

private def adjust (x : InV V W → ZMod 2) : OutV V W → ZMod 2
  | .inl none => 0
  | .inl (some v) => x (.inl (false,v)) + x (.inl (true,v))
  | .inr ⟨i,w⟩ => x (.inr ⟨i,w⟩) + x (.inl (true,site i))

private theorem adjust_port (x : InV V W → ZMod 2) (i : I) (p : External (W i)) :
    adjust site x (outPort site i p) = x (inPort site i p) + x (.inl (true,site i)) := by
  rcases p with b|w
  · cases b <;> simp [adjust,outPort,inPort,ZModModule.add_self]
  · rfl

private theorem pair_shift (a b c : ZMod 2) : (a+c)+(b+c) = a+b := by
  calc _ = (a+b)+(c+c) := by ac_rfl
       _ = _ := by simp [ZModModule.add_self]

private theorem moment_add (T : Finset A) (p q : V → ZMod 2) :
    moment tree T (fun v => p v + q v) = moment tree T p + moment tree T q := by
  simp only [moment,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ac_rfl

theorem lift_even {S : Finset (OutE A B)} (h : Circulation (collapsed tree site station) S) :
    Circulation (original tree site station) (lifted S) := by
  intro x
  have eq := h (adjust site x)
  rw [← toLeft_disjSum_toRight (u := S), moment_out] at eq
  simp only [adjust_port, pair_shift] at eq
  change moment tree S.toLeft (fun v => x (.inl (false,v)) + x (.inl (true,v))) + _ = 0 at eq
  rw [moment_add] at eq
  simpa [lifted,moment_in] using eq

def collapseV : InV V W → OutV V W
  | .inl (false,v) => .inl (some v)
  | .inl (true,_) => .inl none
  | .inr w => .inr w

private theorem collapse_port (i : I) (p : External (W i)) :
    collapseV (inPort site i p) = outPort site i p := by
  rcases p with b|w
  · cases b <;> rfl
  · rfl

theorem project_even {S : Finset (InE A B)} (h : Circulation (original tree site station) S) :
    Circulation (collapsed tree site station) (projected S) := by
  intro x
  have eq := h (x ∘ collapseV)
  rw [← toLeft_disjSum_toRight (u := S), ← toLeft_disjSum_toRight (u := S.toLeft), moment_in] at eq
  rw [projected,moment_out]
  simp only [Function.comp_apply,collapse_port] at eq
  simpa [collapseV,moment,ZModModule.add_self] using eq

/-- Distinct subsets of the edges of a forest have distinct binary
boundaries. -/
def Forest (tree : A → V × V) : Prop :=
  ∀ L R : Finset A, (∀ c, moment tree L c = moment tree R c) → L = R

theorem forest_of_independent {m n} (T : DistinctCycleLengths.Mesh.Edges m n)
    (h : Independent T univ) : Forest T := by
  intro L R same
  apply symmDiff_eq_empty.mp
  apply h _ (subset_univ _)
  intro v
  have eq := same (fun w => if w = v then 1 else 0)
  simp only [moment_boundary,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at eq
  rw [boundary_symmetric_difference,eq,ZModModule.add_self]

private def identifyBoth (x : V → ZMod 2) : InV V W → ZMod 2
  | .inl (_,v) => x v
  | .inr ⟨i,_⟩ => x (site i)

private theorem both_port (x : V → ZMod 2) (i : I) (p : External (W i)) :
    identifyBoth site x (inPort site i p) = x (site i) := by cases p <;> rfl

theorem lift_project_even (forest : Forest tree) {S : Finset (InE A B)}
    (h : Circulation (original tree site station) S) : lifted (projected S) = S := by
  have same := forest S.toLeft.toLeft S.toLeft.toRight (fun x => by
    have eq := h (identifyBoth site x)
    rw [← toLeft_disjSum_toRight (u := S), ← toLeft_disjSum_toRight (u := S.toLeft), moment_in] at eq
    simp only [both_port,ZModModule.add_self,sum_const_zero,add_zero] at eq
    change moment tree S.toLeft.toLeft x + moment tree S.toLeft.toRight x = 0 at eq
    calc
      _ = moment tree S.toLeft.toLeft x +
        (moment tree S.toLeft.toRight x + moment tree S.toLeft.toRight x) := by simp [ZModModule.add_self]
      _ = _ := by rw [← add_assoc,eq,zero_add])
  simp only [lifted,projected,toLeft_disjSum,toRight_disjSum]
  conv_lhs => lhs; rhs; rw [same]
  simp [toLeft_disjSum_toRight]

private theorem project_mono {S R : Finset (InE A B)} (h : S ⊆ R) : projected S ⊆ projected R := by
  exact disjSum_mono (toLeft_subset_toLeft (toLeft_subset_toLeft h)) (toRight_subset_toRight h)

private theorem projected_empty : projected (∅ : Finset (InE A B)) = ∅ := by
  ext (e|e) <;> simp [projected]
private theorem lifted_empty : lifted (∅ : Finset (OutE A B)) = ∅ := by
  ext ((e|e)|e) <;> simp [lifted]

theorem lift_circuit (forest : Forest tree) {S : Finset (OutE A B)}
    (h : Circuit (collapsed tree site station) S) : Circuit (original tree site station) (lifted S) := by
  refine ⟨?_,lift_even tree site station h.2.1,?_⟩
  · by_contra! he
    have eq := congrArg (@projected A I B) he
    exact h.1.ne_empty (by simpa only [projected_lifted,projected_empty] using eq)
  · intro R sub even
    have ps := project_mono sub
    rw [projected_lifted] at ps
    rcases h.2.2 _ ps (project_even tree site station even) with emp|all
    · left
      rw [← lift_project_even tree site station forest even, emp]
      exact lifted_empty
    · right
      rw [← lift_project_even tree site station forest even, all]

theorem lift_cycle [Fintype A] [Fintype V] [Fintype I] [∀ i, Fintype (B i)] [∀ i, Fintype (W i)]
    [DecidableEq V] [DecidableEq I] [∀ i, DecidableEq (W i)] (forest : Forest tree)
    {S : Finset (OutE A B)} (h : Cycle (collapsed tree site station) S) :
    Cycle (original tree site station) (lifted S) :=
  (abstract_circuit_iff ..).mp (lift_circuit tree site station forest ((abstract_circuit_iff ..).mpr h))

def inLength (l r : A → ℝ) (cost : Private B → ℝ) : InE A B → ℝ :=
  Sum.elim (Sum.elim l r) cost

def outLength (l r : A → ℝ) (cost : Private B → ℝ) : OutE A B → ℝ :=
  Sum.elim (fun e => l e + r e) cost

theorem length_lifted (l r : A → ℝ) (cost : Private B → ℝ) (S : Finset (OutE A B)) :
    ∑ e ∈ lifted S, inLength l r cost e = ∑ e ∈ S, outLength l r cost e := by
  conv_rhs => rw [← toLeft_disjSum_toRight (u := S)]
  simp [lifted, inLength, outLength, Finset.sum_disjSum,Finset.sum_add_distrib]

theorem total_length [Fintype A] [Fintype I] [∀ i,Fintype (B i)]
    (l r : A → ℝ) (cost : Private B → ℝ) :
    ∑ e, inLength l r cost e = ∑ e, outLength l r cost e := by
  have h : lifted (univ : Finset (OutE A B)) = univ := by ext ((e|e)|e) <;> simp [lifted]
  simpa only [h] using length_lifted l r cost univ

/-- Connected components as the quotient identifying the ends of every edge. -/
def Components {E U : Type*} (G : E → U × U) :=
  Quot (fun u v => ∃ e, u = (G e).1 ∧ v = (G e).2)

def cl {E U : Type*} (G : E → U × U) (v : U) : Components G := Quot.mk _ v

private theorem along {E U : Type*} (G : E → U × U) (e) : cl G (G e).1 = cl G (G e).2 :=
  Quot.sound ⟨e,rfl,rfl⟩

def lower : Components (original tree site station) → Components (collapsed tree site station) :=
  Quot.lift (fun u => cl _ (collapseV u)) (by
    rintro _ _ ⟨((e|e)|⟨i,b⟩),rfl,rfl⟩
    · exact along (collapsed tree site station) (.inl e)
    · rfl
    · simpa only [original,collapsed,onEnds,collapse_port] using along (collapsed tree site station) (.inr ⟨i,b⟩))

def repr (root : V) : OutV V W → InV V W
  | .inl none => .inl (true,root)
  | .inl (some v) => .inl (false,v)
  | .inr w => .inr w

private theorem all_true_copy (conn : ∀ v w, cl tree v = cl tree w) (v w : V) :
    cl (original tree site station) (.inl (true,v)) = cl (original tree site station) (.inl (true,w)) := by
  let f : Components tree → Components (original tree site station) :=
    Quot.lift (fun u => cl _ (.inl (true,u))) (by
      rintro _ _ ⟨e,rfl,rfl⟩
      exact along (original tree site station) (.inl (.inr e)))
  exact congrArg f (conn v w)

private theorem repr_port (root : V) (conn : ∀ v w, cl tree v = cl tree w)
    (i : I) (p : External (W i)) :
    cl (original tree site station) (repr root (outPort site i p)) =
      cl (original tree site station) (inPort site i p) := by
  rcases p with (_|_)|w
  · rfl
  · exact all_true_copy tree site station conn _ _
  · rfl

def raiseComponent (root : V) (conn : ∀ v w, cl tree v = cl tree w) :
    Components (collapsed tree site station) → Components (original tree site station) :=
  Quot.lift (fun u => cl _ (repr root u)) (by
    rintro _ _ ⟨(e|⟨i,b⟩),rfl,rfl⟩
    · exact along (original tree site station) (.inl (.inl e))
    · change cl _ (repr root (outPort _ i _)) = cl _ (repr root (outPort _ i _))
      rw [repr_port tree site station root conn, repr_port tree site station root conn]
      exact along (original tree site station) (.inr ⟨i,b⟩))

/-- Identifying the connected second tree preserves components, including
when the family of stations is empty. -/
def componentEquiv (root : V) (conn : ∀ v w, (Quot.mk _ v : Components tree) = Quot.mk _ w) :
    Components (original tree site station) ≃ Components (collapsed tree site station) where
  toFun := lower tree site station
  invFun := raiseComponent tree site station root conn
  left_inv q := Quot.inductionOn q (fun u => by
    rcases u with ⟨(_|_),v⟩|w
    · rfl
    · exact all_true_copy tree site station conn _ _
    · rfl)
  right_inv q := Quot.inductionOn q (fun u => by rcases u with (_|v)|w <;> rfl)

theorem rank_eq [Fintype V] [Fintype A] [Fintype I] [∀ i,Fintype (W i)] [∀ i,Fintype (B i)]
    (root : V) (conn : ∀ v w, (Quot.mk _ v : Components tree) = Quot.mk _ w)
    (edge_vertex_count : Fintype.card V = Fintype.card A + 1) :
    Fintype.card (InE A B) + Nat.card (Components (original tree site station)) - Fintype.card (InV V W) =
    Fintype.card (OutE A B) + Nat.card (Components (collapsed tree site station)) - Fintype.card (OutV V W) := by
  rw [Nat.card_congr (componentEquiv tree site station root conn)]
  simp only [InE,OutE,InV,OutV,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,
    edge_vertex_count]
  omega

end DistinctCycleLengths.TwoTrees
