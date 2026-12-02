module

public import DistinctCycleLengths.Certificate
public import DistinctCycleLengths.MeshCatalog

/-! The Appendix A graph templates as edge-labelled multigraphs of the LP. -/
@[expose] public section
namespace DistinctCycleLengths.Certificate
open Shape

theorem order_pos (g : Shape) : 0 < g.order := by cases g <;> decide

def labelled (g : Shape) : Mesh.Edges g.edges.length g.order := fun e =>
  let ab := g.edges[e]
  (⟨ab.1 % g.order, Nat.mod_lt _ (order_pos g)⟩, ⟨ab.2 % g.order, Nat.mod_lt _ (order_pos g)⟩)

theorem endpoints_in_range (g : Shape) :
    g.edges.all (fun ab => ab.1 < g.order && ab.2 < g.order) = true := by cases g <;> decide

def traceEdges (g : Shape) (t : Trace) : Finset (Fin g.edges.length) :=
  Finset.univ.filter (fun e => (t.map Prod.snd).contains e.val)

def traceCycles (g : Shape) := ((walks g).map (fun w => traceEdges g w.2)).toFinset

/-- Change the order of the two finite tests, so that unsuitable degree
patterns are rejected before any cuts are inspected. -/
private def pruned {m n} (G : Mesh.Edges m n) (S : Finset (Fin m)) : Bool :=
  decide (∀ v ∈ Mesh.support G S, Mesh.valency G S v = 2) &&
    Mesh.connectedOn G S (Mesh.support G S)

private theorem pruned_eq {m n} (G : Mesh.Edges m n) (S : Finset (Fin m)) :
    pruned G S = Mesh.isCycleSet G S := Bool.and_comm ..

private def prunedCycles {m n} (G : Mesh.Edges m n) :=
  Finset.univ.filter (fun S => pruned G S)

private theorem prunedCycles_eq {m n} (G : Mesh.Edges m n) :
    prunedCycles G = Mesh.cycles G := by simp [prunedCycles,Mesh.cycles,pruned_eq]

set_option maxRecDepth 4000 in
theorem triangle_edge_sets : Mesh.cycles (labelled triangle) = traceCycles triangle := by
  rw [← prunedCycles_eq]
  decide +kernel

set_option maxRecDepth 4000 in
theorem dipole_edge_sets : Mesh.cycles (labelled dipole) = traceCycles dipole := by
  rw [← prunedCycles_eq]
  decide +kernel

set_option maxRecDepth 4000 in
theorem tetrahedron_edge_sets : Mesh.cycles (labelled tetrahedron) = traceCycles tetrahedron := by
  rw [← prunedCycles_eq]
  decide +kernel

section StarSearch
variable {m n : ℕ} (G : Mesh.Edges m n)

/-- A search step chooses every edge incident with one vertex at once. -/
private def star (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => (G e).1 = v ∨ (G e).2 = v)

private def seenEdges : List (Fin n) → Finset (Fin m)
  | [] => ∅
  | v::vs => star G v ∪ seenEdges vs

private def choices (v : Fin n) : Finset (Finset (Fin m)) :=
  (star G v).powerset.filter (fun D => D = ∅ ∨ Mesh.valency G D v = 2)

private def starCandidates : List (Fin n) → Finset (Finset (Fin m))
  | [] => {∅}
  | v::vs => (starCandidates vs).biUnion fun S =>
      (((choices G v).filter (fun D => D ∩ seenEdges G vs = S ∩ star G v)).image (fun D => D ∪ S))

private theorem valency_star (T : Finset (Fin m)) (v : Fin n) :
    Mesh.valency G (T ∩ star G v) v = Mesh.valency G T v := by
  unfold Mesh.valency
  apply Finset.sum_subset Finset.inter_subset_left
  intro e he hne
  have h : ¬ ((G e).1 = v ∨ (G e).2 = v) := by simpa [he,star] using hne
  simp [not_or.mp h]

private theorem star_choice_of_cycle (T : Finset (Fin m)) (h : T ∈ Mesh.cycles G) (v : Fin n) :
    T ∩ star G v ∈ choices G v := by
  simp only [Mesh.cycles, Finset.mem_filter, Mesh.isCycleSet, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [choices,Finset.mem_filter,Finset.mem_powerset]
  refine ⟨Finset.inter_subset_right, ?_⟩
  by_cases hv : v ∈ Mesh.support G T
  · exact Or.inr ((valency_star G T v).trans (h.2.2 v hv))
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨het, hstar⟩ := Finset.mem_inter.mp he
    simp only [star,Finset.mem_filter,Finset.mem_univ,true_and] at hstar
    apply hv
    rw [Mesh.support,Finset.mem_union]
    rcases hstar with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨e,het,h⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨e,het,h⟩)

private theorem candidates_complete (T : Finset (Fin m)) (h : T ∈ Mesh.cycles G)
    (vs : List (Fin n)) : T ∩ seenEdges G vs ∈ starCandidates G vs := by
  induction vs with
  | nil => simp [seenEdges,starCandidates]
  | cons v vs ih =>
    simp only [starCandidates,Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter]
    refine ⟨_,ih, _, ⟨star_choice_of_cycle G T h v, ?_⟩, ?_⟩
    · ext e; simp only [Finset.mem_inter]; tauto
    · ext e; simp only [seenEdges,Finset.mem_union,Finset.mem_inter]; tauto

private theorem mem_seenEdges (vs : List (Fin n)) (e : Fin m) :
    e ∈ seenEdges G vs ↔ (G e).1 ∈ vs ∨ (G e).2 ∈ vs := by
  induction vs with
  | nil => simp [seenEdges]
  | cons v vs ih => simp only [seenEdges,Finset.mem_union,star,Finset.mem_filter,
      Finset.mem_univ,true_and,List.mem_cons,ih]; tauto

private def grow (S : Finset (Fin m)) (X : Finset (Fin n)) :=
  X ∪ Mesh.support G (S.filter (fun e => (G e).1 ∈ X ∨ (G e).2 ∈ X))

private def reached (S : Finset (Fin m)) (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | k+1 => grow G S (reached S v k)

private theorem reached_uniform (S : Finset (Fin m)) (A : Finset (Fin n)) (v : Fin n)
    (aligned : ∀ e ∈ S, (G e).1 ∈ A ↔ (G e).2 ∈ A)
    (k : ℕ) {w : Fin n} (hw : w ∈ reached G S v k) : w ∈ A ↔ v ∈ A := by
  induction k generalizing w with
  | zero => simpa [reached] using (show w = v from by simpa [reached] using hw) ▸ Iff.rfl
  | succ k ih =>
    simp only [reached, grow, Mesh.support,Finset.mem_union,Finset.mem_image,Finset.mem_filter] at hw
    rcases hw with h | ⟨e,⟨he,h1|h2⟩,rfl⟩ | ⟨e,⟨he,h1|h2⟩,rfl⟩
    · exact ih h
    · exact ih h1
    · exact (aligned e he).trans (ih h2)
    · exact (aligned e he).symm.trans (ih h1)
    · exact ih h2

private theorem choose_connected (S : Finset (Fin m)) (v : Fin n)
    (hv : v ∈ Mesh.support G S) (k : ℕ)
    (cover : reached G S v k = Mesh.support G S) :
    Mesh.connectedOn G S (Mesh.support G S) = true := by
  simp only [Mesh.connectedOn, decide_eq_true_eq]
  refine ⟨⟨v,hv⟩,?_⟩
  intro A h₁ h₂
  by_contra bad
  have aligned : ∀ e ∈ S, (G e).1 ∈ A ↔ (G e).2 ∈ A := by
    intro e he
    have hp : (G e).1 ∈ Mesh.support G S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    have hq : (G e).2 ∈ Mesh.support G S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    by_contra hn
    exact bad ⟨e,he,hp,hq,by tauto⟩
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨ha,haA⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb,hbA⟩ := Finset.mem_sdiff.mp hb
  rw [←cover] at ha hb
  exact hbA ((reached_uniform G S A v aligned k hb).2 ((reached_uniform G S A v aligned k ha).1 haA))

private def separates (S : Finset (Fin m)) (A : Finset (Fin n)) : Bool :=
  decide (((Mesh.support G S ∩ A).Nonempty ∧ (Mesh.support G S \ A).Nonempty) ∧
    ∀ e ∈ S, ((G e).1 ∈ A ↔ (G e).2 ∈ A))

private theorem disconnected_of_separates {S : Finset (Fin m)} {A : Finset (Fin n)}
    (h : separates G S A = true) : Mesh.connectedOn G S (Mesh.support G S) = false := by
  simp only [separates,decide_eq_true_eq] at h
  apply Bool.eq_false_iff.mpr
  intro hc
  simp only [Mesh.connectedOn,decide_eq_true_eq] at hc
  obtain ⟨e,he,_,_,he'⟩ := hc.2 A h.1.1 h.1.2
  have := h.2 e he
  tauto

private def fastConnected (S : Finset (Fin m)) : Bool :=
  if h : (Mesh.support G S).Nonempty then
    let v := (Mesh.support G S).min' h
    let A := reached G S v n
    if A = Mesh.support G S then true else
      if separates G S A then false else Mesh.connectedOn G S (Mesh.support G S)
  else false

private theorem fastConnected_eq (S : Finset (Fin m)) :
    fastConnected G S = Mesh.connectedOn G S (Mesh.support G S) := by
  unfold fastConnected
  split
  · rename_i h
    dsimp only
    split
    · exact (choose_connected G S _ (Finset.min'_mem _ h) n ‹_›).symm
    · split
      · exact (disconnected_of_separates G ‹_›).symm
      · rfl
  · rename_i h
    simp [Mesh.connectedOn,h]

private def tested (S : Finset (Fin m)) := decide (∀ v ∈ Mesh.support G S, Mesh.valency G S v = 2) && fastConnected G S
private theorem tested_eq (S : Finset (Fin m)) : tested G S = pruned G S := by
  rw [tested,pruned,fastConnected_eq]

private def candidateCycles (vs : List (Fin n)) :=
  (starCandidates G vs).filter (fun S => tested G S)

private theorem candidateCycles_eq (vs : List (Fin n)) (hv : ∀ v, v ∈ vs) :
    candidateCycles G vs = Mesh.cycles G := by
  ext T
  simp only [candidateCycles,Mesh.cycles,Finset.mem_filter,Finset.mem_univ,true_and,tested_eq,pruned_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    have full : seenEdges G vs = Finset.univ := by ext e; simp [mem_seenEdges,hv]
    simpa [full] using candidates_complete G T (by simpa [Mesh.cycles] using h) vs

end StarSearch

set_option maxRecDepth 6000 in
set_option maxHeartbeats 600000 in
theorem cube_edge_sets : Mesh.cycles (labelled cube) = traceCycles cube := by
  rw [← candidateCycles_eq _ (List.finRange _) (by simp)]
  decide +kernel

/-- The Petersen certificate evaluates the same star search in stages.
The numbers below are bit sets of edge labels after the indicated vertices.
Each transition is recomputed inside the kernel. -/
private def petEdgeSet (mask : Nat) : Finset (Fin (Shape.edges petersen).length) :=
  Finset.univ.filter (fun e => mask.testBit e.val)

private def petSets (masks : List Nat) := (masks.map petEdgeSet).toFinset

private theorem pet_cons (v : Fin petersen.order) (vs : List (Fin petersen.order)) :
    starCandidates (labelled petersen) (v::vs) = (starCandidates (labelled petersen) vs).biUnion
      (fun S => (((choices (labelled petersen) v).filter (fun D =>
        D ∩ seenEdges (labelled petersen) vs = S ∩ star (labelled petersen) v)).image (fun D => D ∪ S))) := rfl

private def petVertices1 : List (Fin petersen.order) := ([0] : List (Fin 10))
private def petMasks1 : List Nat := [0,3,5,6]

set_option maxRecDepth 6000 in
private theorem pet_stage_1 : starCandidates (labelled petersen) petVertices1 = petSets petMasks1 := by
  decide +kernel

private def petVertices2 : List (Fin petersen.order) := ([7,0] : List (Fin 10))
private def petMasks2 : List Nat := [0,6,2051,2053,16387,16389,18432,18438]

set_option maxRecDepth 6000 in
private theorem pet_stage_2 : starCandidates (labelled petersen) petVertices2 = petSets petMasks2 := by
  change starCandidates (labelled petersen) ((⟨7, by decide⟩ : Fin petersen.order)::petVertices1) = _
  rw [pet_cons, pet_stage_1]
  decide +kernel

private def petVertices3 : List (Fin petersen.order) := ([3,7,0] : List (Fin 10))
private def petMasks3 : List Nat := [0,6,1536,1542,2563,2565,3075,3077,16387,16389,17923,17925,18944,18950,19456,19462]

set_option maxRecDepth 6000 in
private theorem pet_stage_3 : starCandidates (labelled petersen) petVertices3 = petSets petMasks3 := by
  change starCandidates (labelled petersen) ((⟨3, by decide⟩ : Fin petersen.order)::petVertices2) = _
  rw [pet_cons, pet_stage_2]
  decide +kernel

private def petVertices4 : List (Fin petersen.order) := ([4,3,7,0] : List (Fin 10))
private def petMasks4 : List Nat := [0,6,1600,1606,2627,2629,3075,3077,4160,4166,5632,5638,6659,6661,7235,7237,16387,16389,17987,17989,19008,19014,19456,19462,20547,20549,22019,22021,23040,23046,23616,23622]

set_option maxRecDepth 6000 in
private theorem pet_stage_4 : starCandidates (labelled petersen) petVertices4 = petSets petMasks4 := by
  change starCandidates (labelled petersen) ((⟨4, by decide⟩ : Fin petersen.order)::petVertices3) = _
  rw [pet_cons, pet_stage_3]
  decide +kernel

private def petVertices5 : List (Fin petersen.order) := ([9,4,3,7,0] : List (Fin 10))
private def petMasks5 : List Nat := [0,38,1600,1638,2627,2661,3075,3109,4166,4192,5638,5664,6661,6691,7237,7267,16387,16421,17987,18021,19008,19046,19456,19494,20549,20579,22021,22051,23046,23072,23622,23648]

set_option maxRecDepth 6000 in
private theorem pet_stage_5 : starCandidates (labelled petersen) petVertices5 = petSets petMasks5 := by
  change starCandidates (labelled petersen) ((⟨9, by decide⟩ : Fin petersen.order)::petVertices4) = _
  rw [pet_cons, pet_stage_4]
  decide +kernel

private def petVertices6 : List (Fin petersen.order) := ([1,9,4,3,7,0] : List (Fin 10))
private def petMasks6 : List Nat := [0,24,46,54,1600,1624,1646,1654,2627,2651,2669,2677,3075,3099,3117,3125,4166,4190,4200,4208,5638,5662,5672,5680,6661,6685,6699,6707,7237,7261,7275,7283,16387,16411,16429,16437,17987,18011,18029,18037,19008,19032,19054,19062,19456,19480,19502,19510,20549,20573,20587,20595,22021,22045,22059,22067,23046,23070,23080,23088,23622,23646,23656,23664]

set_option maxRecDepth 6000 in
private theorem pet_stage_6 : starCandidates (labelled petersen) petVertices6 = petSets petMasks6 := by
  change starCandidates (labelled petersen) ((⟨1, by decide⟩ : Fin petersen.order)::petVertices5) = _
  rw [pet_cons, pet_stage_5]
  decide +kernel

private def petVertices7 : List (Fin petersen.order) := ([5,1,9,4,3,7,0] : List (Fin 10))
private def petMasks7 : List Nat := [0,54,1624,1646,2627,2677,3099,3117,4166,4208,5662,5672,6661,6707,7261,7275,8216,8238,9792,9846,10843,10861,11267,11317,12382,12392,13830,13872,14877,14891,15429,15475,16387,16437,18011,18029,19008,19062,19480,19502,20549,20595,22045,22059,23046,23088,23646,23656,24603,24621,26179,26229,27224,27246,27648,27702,28765,28779,30213,30259,31262,31272,31814,31856]

set_option maxRecDepth 6000 in
private theorem pet_stage_7 : starCandidates (labelled petersen) petVertices7 = petSets petMasks7 := by
  change starCandidates (labelled petersen) ((⟨5, by decide⟩ : Fin petersen.order)::petVertices6) = _
  rw [pet_cons, pet_stage_6]
  decide +kernel

private def petVertices8 : List (Fin petersen.order) := ([6,5,1,9,4,3,7,0] : List (Fin 10))
private def petMasks8 : List Nat := [0,182,1646,1752,2627,2805,3117,3227,4166,4336,5672,5790,6661,6835,7275,7389,8238,8344,9792,9974,10861,10971,11267,11445,12392,12510,13830,14000,14891,15005,15429,15603,16437,16515,18011,18157,19062,19136,19480,19630,20595,20677,22045,22187,23088,23174,23646,23784,24603,24749,26229,26307,27224,27374,27702,27776,28765,28907,30259,30341,31262,31400,31856,31942]

set_option maxRecDepth 6000 in
private theorem pet_stage_8 : starCandidates (labelled petersen) petVertices8 = petSets petMasks8 := by
  change starCandidates (labelled petersen) ((⟨6, by decide⟩ : Fin petersen.order)::petVertices7) = _
  rw [pet_cons, pet_stage_7]
  decide +kernel

private def petVertices9 : List (Fin petersen.order) := ([2,6,5,1,9,4,3,7,0] : List (Fin 10))
private def petMasks9 : List Nat := [0,438,1752,1902,2805,2883,3117,3483,4336,4422,5672,6046,6661,7091,7389,7531,8238,8600,9974,10048,10971,11117,11267,11701,12510,12648,13830,14256,14891,15261,15603,15685,16437,16771,18157,18267,19136,19318,19480,19886,20677,20851,22045,22443,23088,23430,23784,23902,24603,25005,26307,26485,27374,27480,27702,28032,28907,29021,30259,30597,31262,31656,31942,32112]

set_option maxRecDepth 6000 in
private theorem pet_stage_9 : starCandidates (labelled petersen) petVertices9 = petSets petMasks9 := by
  change starCandidates (labelled petersen) ((⟨2, by decide⟩ : Fin petersen.order)::petVertices8) = _
  rw [pet_cons, pet_stage_8]
  decide +kernel

private def petVertices10 : List (Fin petersen.order) := ([8,2,6,5,1,9,4,3,7,0] : List (Fin 10))
private def petMasks10 : List Nat := [0,438,1752,1902,2805,2883,3117,3483,4336,4422,5672,6046,6661,7091,7389,7531,8238,8600,9974,10048,10971,11117,11267,11701,12510,12648,13830,14256,14891,15261,15603,15685,16437,16771,18157,18267,19136,19318,19480,19886,20677,20851,22045,22443,23088,23430,23784,23902,24603,25005,26307,26485,27374,27480,27702,28032,28907,29021,30259,30597,31262,31656,31942,32112]

set_option maxRecDepth 6000 in
private theorem pet_stage_10 : starCandidates (labelled petersen) petVertices10 = petSets petMasks10 := by
  change starCandidates (labelled petersen) ((⟨8, by decide⟩ : Fin petersen.order)::petVertices9) = _
  rw [pet_cons, pet_stage_9]
  decide +kernel

private theorem pet_connected_0 : (petSets [0,438,1752,1902,2805,2883,3117,3483]).filter (fun S => tested (labelled petersen) S) = petSets [438,1752,1902,2805,2883,3117,3483] := by
  decide +kernel

private theorem pet_connected_1 : (petSets [4336,4422,5672,6046,6661,7091,7389,7531]).filter (fun S => tested (labelled petersen) S) = petSets [4336,4422,5672,6046,6661,7091,7389,7531] := by
  decide +kernel

private theorem pet_connected_2 : (petSets [8238,8600,9974,10048,10971,11117,11267,11701]).filter (fun S => tested (labelled petersen) S) = petSets [8238,8600,9974,10048,10971,11117,11267,11701] := by
  decide +kernel

private theorem pet_connected_3 : (petSets [12510,12648,13830,14256,14891,15261,15603,15685]).filter (fun S => tested (labelled petersen) S) = petSets [12510,12648,13830,14256,14891,15685] := by
  decide +kernel

private theorem pet_connected_4 : (petSets [16437,16771,18157,18267,19136,19318,19480,19886]).filter (fun S => tested (labelled petersen) S) = petSets [16437,16771,18157,18267,19136,19318,19480,19886] := by
  decide +kernel

private theorem pet_connected_5 : (petSets [20677,20851,22045,22443,23088,23430,23784,23902]).filter (fun S => tested (labelled petersen) S) = petSets [20677,20851,22045,23088,23430,23784] := by
  decide +kernel

private theorem pet_connected_6 : (petSets [24603,25005,26307,26485,27374,27480,27702,28032]).filter (fun S => tested (labelled petersen) S) = petSets [24603,25005,26307,27480,27702,28032] := by
  decide +kernel

private theorem pet_connected_7 : (petSets [28907,29021,30259,30597,31262,31656,31942,32112]).filter (fun S => tested (labelled petersen) S) = petSets [28907,29021,30259,30597,31262,31656,31942,32112] := by
  decide +kernel

private theorem pet_parts : petSets petMasks10 = petSets [0,438,1752,1902,2805,2883,3117,3483] ∪ petSets [4336,4422,5672,6046,6661,7091,7389,7531] ∪ petSets [8238,8600,9974,10048,10971,11117,11267,11701] ∪ petSets [12510,12648,13830,14256,14891,15261,15603,15685] ∪ petSets [16437,16771,18157,18267,19136,19318,19480,19886] ∪ petSets [20677,20851,22045,22443,23088,23430,23784,23902] ∪ petSets [24603,25005,26307,26485,27374,27480,27702,28032] ∪ petSets [28907,29021,30259,30597,31262,31656,31942,32112] := by decide +kernel

private theorem pet_traces : petSets [438,1752,1902,2805,2883,3117,3483] ∪ petSets [4336,4422,5672,6046,6661,7091,7389,7531] ∪ petSets [8238,8600,9974,10048,10971,11117,11267,11701] ∪ petSets [12510,12648,13830,14256,14891,15685] ∪ petSets [16437,16771,18157,18267,19136,19318,19480,19886] ∪ petSets [20677,20851,22045,23088,23430,23784] ∪ petSets [24603,25005,26307,27480,27702,28032] ∪ petSets [28907,29021,30259,30597,31262,31656,31942,32112] = traceCycles petersen := by decide +kernel

theorem petersen_edge_sets : Mesh.cycles (labelled petersen) = traceCycles petersen := by
  rw [← candidateCycles_eq (labelled petersen) petVertices10 (by exact (by decide : ∀ v : Fin 10, v ∈ ([8,2,6,5,1,9,4,3,7,0] : List (Fin 10))))]
  change ((starCandidates (labelled petersen) petVertices10).filter (fun S => tested (labelled petersen) S)) = _
  rw [
    pet_stage_10, pet_parts]
  simp only [Finset.filter_union, pet_connected_0, pet_connected_1, pet_connected_2, pet_connected_3, pet_connected_4, pet_connected_5, pet_connected_6, pet_connected_7]
  exact pet_traces

end DistinctCycleLengths.Certificate
