import R5KFairCompileTree

/-! The two exits at the root, in the same game and on a paid world.
The matrix equality concerns syntax and realisation only. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KLogic Tag R5KWorlds
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin OneY.PairPTO OneY.PairPTO.ACA GapStudy.Separation

def initial (j : Bool) := atom (if j then 1 else 0)
@[simp] theorem fixed_initial (f : X → X) : shift f ∘ initial = initial := rfl

def readout (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (w : World) :=
  ∃ (P : N (Option Bool)) (u : Obj), goal Q = .quant true P ∧ P.SmallN ∧ Avail w u ∧
    Yes B o ρ w (P.map (extend initial u)) ∧
    ∀ V : Relation Obj, N.Holds V id (P.map (extend initial u)) ↔ R4Logic.root V Q u

variable {w : World} {o : OrderD} {ρ : Valuation} {B : Body} {Q : Declared.Order}
  {i L k n m : ℕ} {F : Set Formula}

theorem positiveRoot (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1)))
    (h : Yes B o ρ w ((goal Q).map initial)) (cap : (goal Q).depth ≤ L) :
    ∃ v, Core B o ρ Q i L v ∧ Pay v (bank L k) ∧ readout B o ρ Q v := by
  obtain ⟨P,eq,small⟩ := goal_form Q
  rw [eq,N.map] at h
  rw [eq,N.depth] at cap
  have no : No B o ρ w (.quant false (P.map (Option.map initial)).dual) := by
    rwa [No,N.dual,N.dual_dual]
  obtain ⟨v,f,r,u,a,t⟩ := splitForall z.lose pay no (by simpa [N.depth] using cap)
  refine ⟨v,z.move r,r.paid,P,u,eq,small,a,?_,?_⟩
  · rw [extend_inst]
    simp only [No,N.map_dual,N.map_map,Option.map_comp_map,fixed_initial] at t
    simpa only [N.inst,N.map_dual,N.dual_dual] using t
  intro V
  obtain ⟨P',eq',_,same⟩ := goal_witness V Q initial
  rw [eq] at eq'; cases eq'
  rw [N.holds_map,Function.id_comp,← same]

def width (Q : Declared.Order) (m : ℕ) := max 5 (max m (goal Q).depth)

def Exit (B : Body) (o : OrderD) (Q : Declared.Order) (F : Set Formula) (L n : ℕ) :=
  ∃ ρ i v, Core B o ρ Q i L v ∧ Pay v (bank L n) ∧
    (Leaf F B o ρ v ∨ readout B o ρ Q v)

theorem runRoot (d : Tree F false true [goal Q]) (ht : d.height + 1 < m) (cuts : d.cuts < m)
    (z : Core B o ρ Q i L w) (budget : width Q m ≤ L) (pay : Pay w (bank L (n+m+1))) :
    Exit B o Q F L n := by
  have cap : (goal Q).depth ≤ L := by unfold width at budget; omega
  obtain ⟨v,f,h,t|t⟩ := decideN B z.lose pay (A := (goal Q).map initial) (by rwa [N.depth_map])
  · rw [N.map_map,fixed_initial] at t
    obtain ⟨v',d',p',s⟩ := positiveRoot (k := n) (z.move h)
      (h.paid.lower (by unfold bank; omega)) t cap
    exact ⟨ρ,i,v',d',p',.inr s⟩
  rw [N.map_map,fixed_initial] at t
  have a : State B o ρ Q i L v initial false true [goal Q] := by
    refine ⟨z.move h,fun x y m => ?_,rfl,rfl,?_,?_⟩
    · cases m
    · intro A r; obtain rfl := List.mem_singleton.mp r; exact cap
    intro A r; obtain rfl := List.mem_singleton.mp r; exact t
  obtain ⟨v',d',p',s⟩ := run (n := n) d (by unfold width at budget; omega) a
    (h.paid.lower (by unfold bank; omega))
  exact ⟨ρ,i,v',d',p',.inl s⟩

theorem dichotomy (B : Body) (o : OrderD) (n : ℕ) (d : Tree F false true [goal Q])
    (ht : d.height + 1 < m) (cuts : d.cuts < m) (budget : width Q m ≤ L) :
    graph.Script o Q ∨ Exit B o Q F L n := by
  by_cases h : Exit B o Q F L n
  · exact .inr h
  refine .inl ⟨World,game B o L,rules B o (by unfold width at budget; omega),_,n+m+1,?_,
    start B o L _⟩
  intro ρ i w l p a t
  exact h (runRoot d ht cuts (B := B) (ρ := ρ) (i := i)
    ⟨l,by unfold width at budget; omega,a,t⟩ budget p)

theorem fromTrees (B : Body) (o : OrderD) (n : ℕ) : Record.FromTrees fun Q =>
    graph.Script o Q ∨ ∃ (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
    F.Finite ∧ F ⊆ Source.theory ∧ 2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m ∧
    ∀ L ≥ width Q m, Exit B o Q F L n := by
  intro Q F d m fin sub lo ht cuts
  by_cases h : graph.Script o Q
  · exact .inl h
  exact .inr ⟨F,d,m,fin,sub,lo,ht,cuts,fun _ a => (dichotomy B o n d ht cuts a).resolve_left h⟩

#print axioms fromTrees
#print axioms runRoot
end R5KFairCompile
