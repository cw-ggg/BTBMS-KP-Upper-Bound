import R5KFairOrdinalSource
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinal
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

open R5KFairParameters.Conflict (request request_read RowOf)
open R5KFairRegular (matrix collect_mat)
open R5KFairRegular (some_name)
open R5KFairParameters.Conflict (ordered ordered_mat ordered_read GoodSlot)
open R5KLowerRestart.FairRun (graph)

def grid := every 7 2 (bounded 8 1 (R5KFairParameters.Conflict.ordered 8 0 7))

theorem grid_small : Matrix true grid := every_small (by decide)
  (.bd _ _ (by decide) (ordered_mat (by decide) (by decide) (by decide)))

theorem grid_fresh : ¬grid.free false 3 := by
  simp [grid,every,bounded,R5KFairParameters.Conflict.ordered,R5KFairParameters.duo,Formula.free,Formula.imp,bel]

theorem grid_source : Source.Base (Schema.collect grid) := .collect grid_small grid_fresh

theorem grid_real {σ : ℕ → U} (x y : U) : Hits σ grid x y ↔
    ∀ j, Mem V j (σ 2) → Graph.Entry V y x j := by
  have d := @ordered_read U V 0 8 7
  unfold GoodSlot R5KFairParameters.Conflict.TrueAt at d
  simp (disch := decide) only [Hits,Real,grid,every_real,bounded,bel,Formula.Real,d,
    update_self,update_of_ne,Graph.Entry,Mem]

theorem grid_point (x : U) : ∃ y, ∀ j, Mem V j 0 → Graph.Entry V y x j := by
  obtain ⟨z,h⟩ := (Slim.lane ((Line.const (b := false) (dec x)).pair (.base 0))).cover
  refine ⟨z,fun j m => ?_⟩
  obtain ⟨i,rfl⟩ := (zero_iff _).mp m
  let p := code ((decode x).pair (decode (N i)))
  have e : Graph.Pair V p x (N i) := pair_iff.mpr (dec_code _)
  exact ⟨p,h _ ⟨i,by rw [pair_iff.mp e,dec_N]; rfl⟩,e⟩

theorem no_square (z : U) : ¬∀ i j, Graph.Entry V z (N i) (N j) := by
  intro t; obtain ⟨k,r⟩ := (decode z).thin.bound
  have m := entry_iff.mp (t (k+1) (2*k+2)); rw [dec_N,dec_N] at m
  have := r false false _ _ m; unfold Close at this; omega

theorem grid_gap : Gap (fun _ => 0) grid := by
  constructor
  · intro x _; obtain ⟨y,t⟩ := grid_point x; exact ⟨_,(grid_real _ _).mpr t⟩
  intro z; by_contra! h
  obtain ⟨u,r⟩ := union_set z
  apply no_square u
  intro i j; obtain ⟨y,a,t⟩ := h _ (N_mem i)
  obtain ⟨p,b,e⟩ := (grid_real _ _).mp t _ (N_mem j)
  exact ⟨_,(r _).mpr ⟨_,a,b⟩,e⟩

theorem grid_depth : size (Schema.collect grid) = 20 := rfl

variable {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {F : Set Formula}

abbrev zeros := out (fun _ : ℕ => 0)

def Together (o : OrderD) (ρ : Valuation) (L k : ℕ) (w : World) :=
  Pay w (bank L k) ∧ No B o ρ w (tr zeros true (Schema.collect grid)) ∧
  Trace B o ρ L k w (tr zeros true (Schema.collect grid)) ∧
  Yes B o ρ w (tr zeros true (Schema.collect request)) ∧
  (∀ τ, Ready w τ → ¬No B o ρ w (tr τ true (Schema.collect request))) ∧
  ∀ τ p, Ready w τ → Matrix false p → ¬p.free false 1 → size (Schema.foundation p) ≤ L →
    size (Schema.foundation p) < k → ¬No B o ρ w (tr τ true (Schema.foundation p))

theorem tandem (l : Lose o ρ w) (pay : Pay w (bank L (k+2))) (d : 20 ≤ L) (b : 20 < k) :
    ∃ u v f g, Step o ρ w u L (k+1) f ∧ Step o ρ u v L k g ∧ Together o ρ L k v := by
  let A := tr id true (Schema.collect request)
  have h : N.Holds ambient zeros A := by
    unfold A; rw [tr_real (matrix R5KFairParameters.Conflict.source) _ _ (fun _ _ => False),comp_id]
    exact request_actual _
  obtain ⟨u,f,j,e,_⟩ := decide_fixed (A := A) l pay d (Nat.lt_succ_of_lt b) (fun _ => 0)
  have y := e.mpr h
  obtain ⟨v,g,t,n,r⟩ := paid_gap grid_gap grid_small grid_fresh j.lose j.paid d b
  have c := H.carry y t.toKeep (cheap (by rw [depth,N.depth_map]; exact d) _)
  change Yes B o ρ v ((A.map zeros).map (shift g)) at c
  rw [N.map_map,zeros,fixed_out] at c
  unfold A at c; rw [tr_map,comp_id] at c
  refine ⟨u,v,f,g,j,t,t.paid,n,r,c,?_,?_⟩
  · exact fun τ a => (no_bad R5KFairParameters.Conflict.source (request_actual τ) a t.lose t.paid d b).1
  exact fun τ p a m fr u v => (no_bad (.induction m fr) (induction_actual τ m fr) a t.lose t.paid u v).1

theorem grid_paid (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+2))) (d : 20 ≤ L)
    (b : 20 < k) (m : Schema.collect grid ∈ F) :
    ∃ v, Core B o ρ Q i L v ∧ Leaf F B o ρ v ∧ Together o ρ L k v := by
  obtain ⟨u,v,_,_,j,t,h⟩ := tandem z.lose pay d b
  exact ⟨v,(z.move j).move t,.source _ m grid_source _ (ready _ _) h.2.1,h⟩

theorem concrete (o : OrderD) : ∃ ρ v, Lose o ρ v ∧ Together o ρ 20 21 v := by
  obtain ⟨p,d,l,_,edge⟩ := graph.pair (bank 20 (21+2))
  let w : World := ⟨d,{p.val},by simpa using (show p.val < d.val from l),{0},bank 20 (21+2)⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o d)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank 20 (21+2)) := ⟨_,Finset.mem_singleton_self _,edge⟩
  obtain ⟨_,v,_,_,_,j,h⟩ := tandem loss pay le_rfl (by decide)
  exact ⟨_,v,j.lose,h⟩

end R5KFairOrdinal
