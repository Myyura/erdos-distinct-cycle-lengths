module

public import Std

/-! Appendix A. Coordinates on the length axis are in units of 1/4800,
and density numerators are in units of 1/7200000. All decisions in this
file use the Lean kernel. -/
@[expose] public section
namespace DistinctCycleLengths.Certificate

inductive Shape where
  | triangle | dipole | tetrahedron | cube | petersen
  deriving DecidableEq, Repr
open Shape

abbrev Edge := Nat × Nat

def Shape.order : Shape → Nat
  | triangle => 3 | dipole => 2 | tetrahedron => 4 | cube => 8 | petersen => 10

/-- The ten two-element subsets of a five-element set, as bit masks. -/
def masks := [3, 5, 9, 17, 6, 10, 18, 12, 20, 24]

def Shape.edges (g : Shape) : List Edge :=
  if g = dipole then [(0,1), (0,1), (0,1)]
  else (List.range g.order).flatMap fun i =>
    ((List.range g.order).filter fun j =>
      i < j && (match g with
        | cube => [1,2,4].contains (i ^^^ j)
        | petersen => (masks[i]! &&& masks[j]!) == 0
        | _ => true)).map fun j => (i,j)

def Shape.rank (g : Shape) := g.edges.length + 1 - g.order

/-- An entry is the neighboring vertex and the edge identifier. Parallel
edges thus remain distinguishable. -/
def Shape.incident (g : Shape) (v : Nat) : List (Nat × Nat) :=
  g.edges.zipIdx.filterMap fun ((i,j),id) =>
    if i = v then some (j,id) else if j = v then some (i,id) else none

/-- Reachability from vertex zero through the actual undirected edge list. -/
inductive Reach (g : Shape) : Nat → Prop
  | zero : Reach g 0
  | step {u v e : Nat} : Reach g u → (u,e) ∈ g.incident v → Reach g v

private def reaches (g : Shape) : Nat → Nat → Bool
  | 0, v => v == 0
  | n+1, v => v == 0 || (g.incident v).any (fun a => reaches g n a.1)

private theorem reaches_sound (g : Shape) (n v : Nat) (h : reaches g n v = true) : Reach g v := by
  induction n generalizing v with
  | zero => simp [reaches] at h; subst v; exact Reach.zero
  | succ n ih =>
    simp only [reaches, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨⟨u,e⟩,ha,hu⟩
    · exact Reach.zero
    · exact Reach.step (ih u hu) ha

private theorem all_reach (g : Shape) :
    (List.range g.order).all (reaches g 4) = true := by cases g <;> decide

theorem connected (g : Shape) {v : Nat} (hv : v < g.order) : Reach g v :=
  reaches_sound g 4 v (List.all_eq_true.mp (all_reach g) v (List.mem_range.mpr hv))

abbrev Step := Nat × Nat
abbrev Trace := List Step

/-- A trace step gives its arrival vertex and edge identifier. A canonical
closing path ends by returning to the root along a larger-numbered edge
than the first. Its internal vertices are new and larger than the root. -/
def Closing (adj : Nat → List Step) (root first : Nat) (seen : List Nat)
    (v : Nat) : Trace → Prop
  | [] => False
  | a :: t => a ∈ adj v ∧
      ((a.1 = root ∧ first < a.2 ∧ t = []) ∨
       (root < a.1 ∧ a.1 ∉ seen ∧ Closing adj root first (a.1 :: seen) a.1 t))

def closePaths (adj : Nat → List Step) (root first : Nat) (seen : List Nat)
    (v : Nat) : Nat → List Trace
  | 0 => []
  | fuel + 1 => (adj v).flatMap fun a =>
      (if a.1 = root ∧ first < a.2 then [[a]] else []) ++
      (if root < a.1 ∧ a.1 ∉ seen then
         (closePaths adj root first (a.1 :: seen) a.1 fuel).map (a :: ·)
       else [])

theorem mem_closePaths (adj : Nat → List Step) (root first : Nat) (seen : List Nat)
    (v fuel : Nat) (t : Trace) : t ∈ closePaths adj root first seen v fuel ↔
      Closing adj root first seen v t ∧ t.length ≤ fuel := by
  induction fuel generalizing seen v t with
  | zero => cases t <;> simp [closePaths, Closing]
  | succ n ih =>
    cases t with
    | nil => simp [closePaths, Closing]
    | cons a t =>
      simp only [closePaths, List.mem_flatMap, List.mem_append, List.mem_ite_nil_right,
        List.mem_singleton, List.mem_map, List.cons.injEq, Closing, List.length_cons, ih]
      constructor
      · rintro ⟨b,hb,⟨⟨h1,h2⟩,he,ht⟩ | ⟨⟨h1,h2⟩,w,⟨hw,hlen⟩,he,ht⟩⟩
        · subst b; subst t
          exact ⟨⟨hb, Or.inl ⟨h1,h2,rfl⟩⟩, by simp⟩
        · subst b; subst w
          exact ⟨⟨hb, Or.inr ⟨h1,h2,hw⟩⟩, by omega⟩
      · rintro ⟨⟨hb,h⟩,hlen⟩
        rcases h with ⟨h1,h2,ht⟩ | ⟨h1,h2,hw⟩
        · exact ⟨a,hb, Or.inl ⟨⟨h1,h2⟩,rfl,ht⟩⟩
        · exact ⟨a,hb, Or.inr ⟨⟨h1,h2⟩,t,⟨hw,by omega⟩,rfl,rfl⟩⟩

/-- A rooted, oriented representative of an undirected cycle, with the
least vertex first and with its two incident edge IDs in increasing order.
The steps include the return to the root. -/
def Canonical (g : Shape) (v : Nat) : Trace → Prop
  | [] => False
  | a :: t => v < g.order ∧ a ∈ g.incident v ∧ v < a.1 ∧
      Closing g.incident v a.2 [a.1,v] a.1 t ∧ (a :: t).length ≤ g.order

def walksAt (g : Shape) (v : Nat) := (g.incident v).flatMap fun a =>
  if v < a.1 then
    (closePaths g.incident v a.2 [a.1,v] a.1 (g.order - 1)).map (a :: ·)
  else []

def walks (g : Shape) : List (Nat × Trace) := (List.range g.order).flatMap fun v =>
  (walksAt g v).map fun t => (v,t)

theorem mem_walks (g : Shape) (v : Nat) (t : Trace) :
    (v,t) ∈ walks g ↔ Canonical g v t := by
  simp only [walks, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨w,hw,s,hs,rfl,rfl⟩
    have hv := List.mem_range.mp hw
    simp only [walksAt,List.mem_flatMap,List.mem_ite_nil_right,List.mem_map] at hs
    obtain ⟨a,ha,hva,s,hs,rfl⟩ := hs
    have ⟨hc,hl⟩ := (mem_closePaths ..).mp hs
    exact ⟨hv,ha,hva,hc,by simp; omega⟩
  · cases t with
    | nil => simp [Canonical]
    | cons a t =>
      rintro ⟨hv,ha,hva,hc,hl⟩
      refine ⟨v,List.mem_range.mpr hv,a::t,?_,rfl,rfl⟩
      simp only [walksAt,List.mem_flatMap,List.mem_ite_nil_right,List.mem_map]
      exact ⟨a,ha,hva,t,(mem_closePaths ..).mpr ⟨hc,by simp at hl; omega⟩,rfl⟩

def cycleSizes (g : Shape) := (walks g).map (fun w => w.2.length)

/-- An integer encodes the set of used edge IDs as bits. -/
def support (t : Trace) := t.foldl (fun acc a => acc ||| 2^a.2) 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
theorem distinct_edge_sets (g : Shape) :
    ((walks g).map (fun w => support w.2)).Nodup := by
  cases g <;> decide

/-- The complete multiset of lengths, compressed as (size, multiplicity). -/
def spectrum : Shape → List (Nat × Nat)
  | triangle => [(3,1)]
  | dipole => [(2,3)]
  | tetrahedron => [(3,4),(4,3)]
  | cube => [(4,6),(6,16),(8,6)]
  | petersen => [(5,12),(6,10),(8,15),(9,20)]

def expandedSpectrum (g : Shape) : List Nat :=
  (spectrum g).flatMap (fun (s,m) => List.replicate m s)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
theorem cycle_spectra (g : Shape) : (cycleSizes g).Perm (expandedSpectrum g) := by
  cases g <;> decide

structure Row where
  graph : Shape
  left : Nat
  right : Nat
  weight : Nat
  deriving Repr, DecidableEq

def rows : List Row := [
  ⟨triangle,0,52,10000⟩, ⟨dipole,39,54,4444⟩,
  ⟨tetrahedron,48,60,3750⟩, ⟨tetrahedron,60,62,3185⟩, ⟨tetrahedron,62,64,2353⟩,
  ⟨cube,54,56,418⟩, ⟨cube,56,61,1034⟩, ⟨cube,61,70,572⟩,
  ⟨cube,70,72,447⟩, ⟨cube,72,73,321⟩,
  ⟨petersen,49,51,108⟩, ⟨petersen,51,60,385⟩, ⟨petersen,60,62,602⟩,
  ⟨petersen,62,64,810⟩, ⟨petersen,64,67,1398⟩, ⟨petersen,67,70,952⟩,
  ⟨petersen,70,72,295⟩, ⟨petersen,72,74,144⟩]

theorem row_parameters : rows.length = 18 ∧
    rows.all (fun r => r.left < r.right && 0 < r.weight) = true := by decide

/-- Numerators over 800000 and 128000000, respectively, from integrating
the rank and the linear total edge length on each scaling interval. -/
def rankNum (r : Row) := r.graph.rank * r.weight * (r.right - r.left)
def costNum (r : Row) := r.graph.rank * r.weight * (r.right^2 - r.left^2)

theorem integrated_rank : (rows.map rankNum).sum = 969991 := by decide
theorem integrated_cost : (rows.map costNum).sum = 614361 * 125 := by decide

/-- After scaling lengths and mass by two, 4(R-M) = 49/20 + 687/6400000. -/
theorem scaled_profit :
    4 * (160 * (rows.map rankNum).sum - (rows.map costNum).sum) =
      49 * 6400000 + 687 * 20 := by decide

theorem scaled_profit_gt :
    49 * 6400000 < 4 * (160 * (rows.map rankNum).sum - (rows.map costNum).sum) := by decide

/-- One interval for cycles of a common size in one row. -/
structure Band where
  lo : Nat
  hi : Nat
  mass : Nat
  deriving Repr, DecidableEq

def lengthUnits (g : Shape) (s : Nat) := 60 * s * g.rank / g.edges.length

theorem exact_units (g : Shape) :
    (spectrum g).all (fun (s,_) =>
      let l := lengthUnits g s
      0 < l && l * g.edges.length == 60 * s * g.rank && (43200 / l) * l == 43200) = true := by
  cases g <;> decide

def bands : List Band := rows.flatMap fun r =>
  (spectrum r.graph).map fun (s,m) =>
    let l := lengthUnits r.graph s
    ⟨l*r.left, l*r.right, r.weight*m*(43200/l)⟩

def Band.active (b : Band) (x : Nat) : Prop := b.lo ≤ x ∧ x < b.hi
instance (b : Band) (x : Nat) : Decidable (b.active x) := inferInstanceAs (Decidable (_ ∧ _))

def height (x : Nat) (bs : List Band) : Nat :=
  (bs.map fun b => if b.active x then b.mass else 0).sum

/-- The last start at or before a given coordinate; zero also serves as an
anchor to the left of every start. -/
private def anchor (x : Nat) : List Band → Nat
  | [] => 0
  | b :: bs => if b.lo ≤ x then max b.lo (anchor x bs) else anchor x bs

private theorem anchor_le (x : Nat) (bs : List Band) : anchor x bs ≤ x := by
  induction bs with
  | nil => simp [anchor]
  | cons b bs ih => simp only [anchor]; split <;> omega

private theorem le_anchor (x : Nat) (bs : List Band) (b : Band)
    (hb : b ∈ bs) (hx : b.lo ≤ x) : b.lo ≤ anchor x bs := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with h | h
    · subst c
      simp only [anchor, ite_eq_left hx]
      omega
    · have := ih h
      simp only [anchor]
      split <;> omega

private theorem anchor_start (x : Nat) (bs : List Band) :
    anchor x bs = 0 ∨ ∃ b ∈ bs, b.lo = anchor x bs := by
  induction bs with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    have propagate (he : anchor x (b::bs) = anchor x bs) :
        anchor x (b::bs) = 0 ∨ ∃ c ∈ b::bs, c.lo = anchor x (b::bs) := by
      rw [he]
      rcases ih with hz | ⟨c,hc,eq⟩
      · exact Or.inl hz
      · exact Or.inr ⟨c, List.mem_cons_of_mem b hc, eq⟩
    by_cases h : b.lo ≤ x
    · by_cases k : anchor x bs ≤ b.lo
      · exact Or.inr ⟨b, by simp, by simp [anchor,h,Nat.max_eq_left k]⟩
      · exact propagate (by simp [anchor,h,Nat.max_eq_right (by omega : b.lo ≤ anchor x bs)])
    · exact propagate (by simp [anchor,h])

private theorem height_mono_active (x y : Nat) (bs : List Band)
    (h : ∀ b ∈ bs, b.active x → b.active y) : height x bs ≤ height y bs := by
  induction bs with
  | nil => simp [height]
  | cons b bs ih =>
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    have hh := h b (List.mem_cons_self)
    by_cases hx : b.active x
    · simp [height, hx, hh hx] at ht ⊢
      exact ht
    · simp only [height, List.map_cons, List.sum_cons, ite_eq_right hx, Nat.zero_add] at *
      omega

private theorem capacity_from_starts (bs : List Band) (limit : Nat)
    (zero : height 0 bs ≤ limit)
    (starts : ∀ b ∈ bs, height b.lo bs ≤ limit) (x : Nat) : height x bs ≤ limit := by
  have bound : height (anchor x bs) bs ≤ limit := by
    rcases anchor_start x bs with h | ⟨b,hb,h⟩
    · simpa [h] using zero
    · simpa [← h] using starts b hb
  apply Nat.le_trans _ bound
  apply height_mono_active
  intro b hb ⟨hl,hr⟩
  exact ⟨le_anchor x bs b hb hl, Nat.lt_of_le_of_lt (anchor_le x bs) hr⟩

private theorem initial_capacity : height 0 bands ≤ 7200000 := by decide

set_option maxHeartbeats 1200000 in
private theorem start_capacities :
    bands.all (fun b => decide (height b.lo bands ≤ 7200000)) = true := by decide

/-- Pointwise capacity on all mesh cells. The cell at x represents the
half-open interval [x/4800,(x+1)/4800). -/
theorem capacity (x : Nat) : height x bands ≤ 7200000 := by
  apply capacity_from_starts bands _ initial_capacity _ x
  intro b hb
  exact of_decide_eq_true (List.all_eq_true.mp start_capacities b hb)

end DistinctCycleLengths.Certificate

end
