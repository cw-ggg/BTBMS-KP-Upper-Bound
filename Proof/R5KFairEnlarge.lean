import R5KFairEnlargeProgram
/-! A fixed bad instance on the given proof and an independent explicit failure. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic
open R5KLowerRestart.FairRun (graph)
open R5KFairFamilies (Ready single withOmega)
open R5KFairParameters.Conflict (request)
open R5KFairOrdinal (Used grid grid_source)

variable {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {F : Set Formula} {q : Formula} {σ : ℕ → U}

abbrev enlargedGame (o : OrderD) (d : 5 ≤ L) : graph.Public World o := publicGame B o d

structure Witness (d : Tree F false true [goal Q]) (q : Formula) (σ : ℕ → U) : Prop where
  used : Used (Schema.collect q) d
  source : Schema.collect q ∈ F
  mat : Matrix true q
  fresh : ¬q.free false 3
  point : ∃ g, Chosen σ q g
  escape : ∀ g, Chosen σ q g → ¬Cover (Output σ g)
  beyond : q ≠ grid ∧ q ≠ request ∧ ¬Solves σ q

theorem locate (d : Tree F false true [goal Q]) : ∃ q σ, Witness d q σ := by
  obtain ⟨q,a,j,m,f,τ,g,b⟩ := defect d
  obtain ⟨p,e⟩ := gap_characterization.mp g
  exact ⟨q,τ,a,j,m,f,p,e,b⟩
theorem Witness.gap {d : Tree F false true [goal Q]} (t : Witness d q σ) : Gap σ q :=
  gap_characterization.mpr ⟨t.point,t.escape⟩

def Paid (o : OrderD) (Q : Declared.Order) (F : Set Formula) (q : Formula) (σ : ℕ → U)
    (L k : ℕ) := ∃ ρ i w, Core B o ρ Q i L w ∧ Pay w (bank L k) ∧ Ready w (out σ) ∧
      No B o ρ w (tr (out σ) true (Schema.collect q)) ∧
      Trace B o ρ L k w (tr (out σ) true (Schema.collect q)) ∧ Leaf F B o ρ w

theorem Witness.paid {d : Tree F false true [goal Q]} (t : Witness d q σ)
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1))) (u : size (Schema.collect q) ≤ L)
    (b : size (Schema.collect q) < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      No B o ρ v (tr (out σ) true (Schema.collect q)) ∧
      Trace B o ρ L k v (tr (out σ) true (Schema.collect q)) ∧ Leaf F B o ρ v := by
  obtain ⟨v,f,j,n,a⟩ := paid_gap t.gap t.mat t.fresh z.lose pay u b
  exact ⟨v,f,j,z.move j,j.paid,n,a,.source _ t.source (.collect t.mat t.fresh) _ (ready v σ) n⟩

theorem core_of_no_script (o : OrderD) (h : ¬graph.Script o Q) (len : 5 ≤ L) (k : ℕ) :
    ∃ ρ i w, Core B o ρ Q i L w ∧ Pay w (bank L k) := by
  by_contra no
  apply h
  refine ⟨World,game B o L,rules B o len,_,k,?_,start B o L _⟩
  intro ρ i w l p a t
  exact no ⟨ρ,i,w,⟨l,len,a,t⟩,p⟩

theorem analyse (o : OrderD) (d : Tree F false true [goal Q]) :
    ∃ q σ, Witness d q σ ∧ (graph.Script o Q ∨
      ∀ L, 5 ≤ L → size (Schema.collect q) ≤ L → ∀ k, size (Schema.collect q) < k →
        Paid o Q F q σ L k) := by
  obtain ⟨q,τ,t⟩ := locate d
  refine ⟨q,τ,t,or_iff_not_imp_left.mpr ?_⟩
  intro no L len u k b
  obtain ⟨ρ,i,_,z,pay⟩ := core_of_no_script o no len (k+1)
  obtain ⟨v,_,_,c,p,n,a,m⟩ := t.paid z pay u b
  exact ⟨ρ,i,v,c,p,ready v τ,n,a,m⟩


abbrev zeros := out (fun _ : ℕ => 0)
def cost := size (Schema.collect Series.req)

def Together (o : OrderD) (ρ : Valuation) (w : World) (L k : ℕ) :=
  Pay w (bank L k) ∧ No B o ρ w (tr zeros true (Schema.collect Series.req)) ∧
  Trace B o ρ L k w (tr zeros true (Schema.collect Series.req)) ∧
  Yes B o ρ w (tr zeros true (Schema.collect grid)) ∧
  (∀ τ, Ready w τ → ¬No B o ρ w (tr τ true (Schema.collect grid))) ∧
  ∀ τ, Ready w τ → ¬No B o ρ w (tr τ true (Schema.collect request))

theorem tandem (l : Lose o ρ w) (pay : Pay w (bank L (k+2))) (d : max 20 cost ≤ L)
    (b : max 20 cost < k) :
    ∃ u v f g, Step o ρ w u L (k+1) f ∧ Step o ρ u v L k g ∧ Together o ρ v L k := by
  have h : 20 ≤ L := by omega
  have a : 20 < k := by omega
  let A := tr id true (Schema.collect grid)
  have t : N.Holds ambient zeros A := by
    unfold A; rw [tr_real (R5KFairRegular.matrix grid_source) _ _ (fun _ _ => False),comp_id]
    exact grid_actual _
  obtain ⟨u,f,j,e,_⟩ := decide_fixed (A := A) l pay h (Nat.lt_succ_of_lt a) (fun _ => 0)
  obtain ⟨v,g,r,n,s⟩ := paid_gap series_gap Series.mat Series.fresh j.lose j.paid
    (show cost ≤ L by omega) (show cost < k by omega)
  have y := H.carry (e.mpr t) r.toKeep (cheap (by rw [depth,N.depth_map]; exact h) _)
  change Yes B o ρ v ((A.map zeros).map (shift g)) at y
  rw [N.map_map,zeros,fixed_out] at y
  unfold A at y; rw [tr_map,comp_id] at y
  exact ⟨u,v,f,g,j,r,r.paid,n,s,y,
    fun τ z => (no_bad grid_source (grid_actual τ) z r.lose r.paid h a).1,
    fun τ z => (no_bad R5KFairParameters.Conflict.source (request_actual τ) z r.lose r.paid h a).1⟩

theorem series_paid (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+2))) (d : max 20 cost ≤ L)
    (b : max 20 cost < k) (m : Schema.collect Series.req ∈ F) :
    ∃ v, Core B o ρ Q i L v ∧ Leaf F B o ρ v ∧ Together o ρ v L k := by
  obtain ⟨u,v,_,_,j,t,h⟩ := tandem z.lose pay d b
  exact ⟨v,(z.move j).move t,.source _ m Series.source _ (ready _ _) h.2.1,h⟩

theorem concrete (o : OrderD) (d : max 20 cost ≤ L) (b : max 20 cost < k) :
    ∃ ρ v, Lose o ρ v ∧ Together o ρ v L k := by
  obtain ⟨p,c,l,_,edge⟩ := graph.pair (bank L (k+2))
  let w : World := ⟨c,{p.val},by simpa using (show p.val < c.val from l),{0},bank L (k+2)⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o c)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank L (k+2)) := ⟨_,Finset.mem_singleton_self _,edge⟩
  obtain ⟨_,v,_,_,_,j,h⟩ := tandem loss pay d b
  exact ⟨_,v,j.lose,h⟩

#print axioms Series.Forms.force
#print axioms Series.source
#print axioms Series.cut_source
#print axioms series_paid
#print axioms Op.paid
#print axioms grid_paid
#print axioms analyse
#print axioms concrete
#print axioms gap_characterization
#print axioms actual_criterion
#print axioms no_root
#print axioms no_test
#print axioms movement
#print axioms separate
end R5KFairEnlarge
