module
public import DistinctCycleLengths.V2KernelSimpleDensity
public import DistinctCycleLengths.V2KernelBlockReserve

/-! Block descent for an edge-deletion child. Weak leaves have a
two-unit defect measured in the underlying simple graph. Both the
defect and the character reserve pass through physical two-sums. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Structure RigidApex TwoTrees SimpleGraph Mesh Mesh.EarCount Mesh.Subdivision
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E V F U : Type} {g : E → V × V} {h : F → U × U}

def BlockAlternative [Fintype E] [Fintype V] [DecidableEq E] (g : E → V × V) : Prop :=
  HasOddReserve g (strongCredit g) ∨ (2≤simpleDefect g ∧ HasOddReserve g 0)

abbrev KernelLeaves (bound : ℕ) := ∀ {X : Type} [Fintype X] [DecidableEq X]
  (H : SimpleGraph X) [DecidableRel H.Adj], VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
    sizeRank H≤bound → StrongOrBaseline (ends H)

def BlockStage [Fintype E] [Fintype V] [DecidableEq E] (g : E → V × V) : Prop :=
  -1≤excessRank g ∧ ∀ bound : ℕ,excessRank g+2≤bound → KernelLeaves bound → BlockAlternative g

theorem BlockStage.transport [Fintype E] [Fintype V] [Fintype F] [Fintype U] [DecidableEq E] [DecidableEq F]
    (s : BlockStage g) (L : Relabelling g h) : BlockStage h := by
  have rank := excess_relabelling L
  refine ⟨by rw [←rank];exact s.1,?_⟩
  intro bound le leaves
  rcases s.2 bound (rank ▸ le) leaves with full|⟨defect,weak⟩
  · exact Or.inl ((credit_relabelling L) ▸ odd_reserve_transport L full)
  · exact Or.inr ⟨(simpleDefect_relabelling L) ▸ defect,odd_reserve_transport L weak⟩

theorem BlockStage.ofBaseline [Fintype E] [Fintype V] [DecidableEq E]
    (rank : -1≤excessRank g) (defect : 2≤simpleDefect g) (src : HasOddReserve g 0) : BlockStage g :=
  ⟨rank,fun _ _ _ => Or.inr ⟨defect,src⟩⟩

private theorem odd_source_decEq [Fintype E] [Fintype V] {i j : DecidableEq E} {x : ℝ}
    (p : @HasOddReserve E V _ _ i g x) : @HasOddReserve E V _ _ j g x := by
  cases Subsingleton.elim i j
  exact p

theorem BlockStage.split [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (D : PhysicalSplit g) (left : BlockStage D.leftEnds) (right : BlockStage D.rightEnds) :
    BlockStage g := by
  have eq : excessRank D.leftEnds+excessRank D.rightEnds+1=excessRank g := by
    change (↑(Fintype.card (Option ↥D.left.edges)) - ↑(Fintype.card ↥D.left.verts)-1 : ℤ) +
      (↑(Fintype.card (Option ↥D.right.edges)) - ↑(Fintype.card ↥D.right.verts)-1)+1 = _
    unfold excessRank
    linarith only [D.euler_rank]
  have ll := left.1
  have rr := right.1
  refine ⟨by omega,?_⟩
  intro bound le leaves
  have a := left.2 bound (by omega) leaves
  have b := right.2 bound (by omega) leaves
  have join {x y : ℝ} (l : HasOddReserve D.leftEnds x) (r : HasOddReserve D.rightEnds y) :
      HasOddReserve g (x+y) := odd_source_decEq (odd_reserve_two_sum D (a:=x) (b:=y)
        (odd_source_decEq l) (odd_source_decEq r))
  rcases a with l|⟨dl,l⟩ <;> rcases b with r|⟨dr,r⟩
  · have count : (((Fintype.card (Option ↥D.left.edges):ℝ)-Fintype.card ↥D.left.verts+1)+
      ((Fintype.card (Option ↥D.right.edges):ℝ)-Fintype.card ↥D.right.verts+1))=
      ((Fintype.card E:ℝ)-Fintype.card V+1)+1 := by exact_mod_cast D.euler_rank
    apply Or.inl (odd_reserve_mono _ (join l r))
    have calcCredit (x y z : ℝ) (eq : x+y=z+1) :
        3398/1557*z-scoreBaseline z ≤ (3398/1557*x-scoreBaseline x)+(3398/1557*y-scoreBaseline y) := by
      unfold scoreBaseline
      linarith only [eq]
    exact calcCredit _ _ _ count
  · exact Or.inl (odd_reserve_mono (by simpa only [add_zero,zero_add] using credit_antitone (g:=D.leftEnds) (h:=g) (by omega))
      (join l r))
  · exact Or.inl (odd_reserve_mono (by simpa only [add_zero,zero_add] using credit_antitone (g:=D.rightEnds) (h:=g) (by omega))
      (join l r))
  · have defect := two_sum_simpleDefect D
    exact Or.inr ⟨by omega,by simpa using join l r⟩

private theorem roads_defect (k : ℕ) : 2≤simpleDefect (roads k) := by
  have sub : endpointPairs (roads k) ⊆ {s(0,1)} := by
    intro x hx
    obtain ⟨e,rfl⟩ := (mem_endpointPairs _).mp hx
    exact mem_singleton_self _
  have count := card_le_card sub
  simp only [card_singleton] at count
  unfold simpleDefect
  simp only [Fintype.card_fin]
  omega

theorem two_roads_stage : BlockStage (roads 2) := by
  apply BlockStage.ofBaseline (by norm_num [excessRank]) (roads_defect _)
  apply polygon_odd_reserve _ rfl
  exact (abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp (by decide))

theorem three_roads_stage : BlockStage (roads 3) :=
  BlockStage.ofBaseline (by norm_num [excessRank]) (roads_defect _) three_roads_odd_reserve

theorem triangle_stage : BlockStage triangle := by
  apply BlockStage.ofBaseline (by norm_num [excessRank])
  · rw [simpleDefect_of_injective (g:=triangle) (by decide)]
    norm_num [densityDefect]
  · apply polygon_odd_reserve _ rfl
    exact (abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp (by decide))

theorem BlockStage.ofRigid {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]
    (conn : VertexConnectivity H 3) : BlockStage (ends H) := by
  have nonneg := rigid_excess_nonneg H conn
  refine ⟨by omega,?_⟩
  intro bound limit leaves
  rw [rigid_excess H conn] at limit
  rcases three_cut_constituents H bound leaves conn (by omega) with full|⟨defect,base⟩
  · exact Or.inl full.toOdd
  · exact Or.inr ⟨(simpleDefect_ends H).symm ▸ defect,base.toOdd⟩

theorem biconnected_block_stage {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (nl : ∀ e,(g e).1≠(g e).2) (conn : BiconnectedOn g univ univ)
    (eligible : (Fintype.card V=2 ∧ 2≤Fintype.card E) ∨ 3≤Fintype.card V) : BlockStage g := by
  exact biconnected_induction (fun h => BlockStage h) (fun L src => src.transport L) two_roads_stage
    three_roads_stage triangle_stage (fun D => BlockStage.split D) (fun H => BlockStage.ofRigid H)
    g nl conn eligible

end
end DistinctCycleLengths.V2.TwoState.Hull
