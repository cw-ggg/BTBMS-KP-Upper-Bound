import R5KFairRegularPositive
import R5KFairRegularLayer
import R5KFairInduction
/-! A fixed, actually used collection instance at every budget. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {F : Set Formula} {p q : Formula} {σ : ℕ → U}

structure Witness (d : Tree F false true [goal Q]) (q : Formula) (σ : ℕ → U) (r : ℕ) : Prop where
  used : Used (Schema.collect q) d
  source : Schema.collect q ∈ F
  mat : Matrix true q
  fresh : ¬q.free false 3
  uncapped : ¬Caps q
  gap : Gap σ q
  escape : Escape σ q r

theorem locate (d : Tree F false true [goal Q]) : ∃ q σ r, Witness d q σ r := by
  obtain ⟨q,a,j,m,f,n,τ,g⟩ := defect d
  obtain ⟨r,e⟩ := g.escape
  exact ⟨q,τ,r,a,j,m,f,n,g,e⟩

def Paid (o : OrderD) (Q : Declared.Order) (F : Set Formula) (q : Formula) (σ : ℕ → U)
    (L k : ℕ) := ∃ ρ i w, Core B o ρ Q i L w ∧ Pay w (bank L k) ∧ Ready w (out σ) ∧
      No B o ρ w (tr (out σ) true (Schema.collect q)) ∧
      Trace B o ρ L k w (tr (out σ) true (Schema.collect q)) ∧ Leaf F B o ρ w

theorem Witness.paid {d : Tree F false true [goal Q]} {r : ℕ} (t : Witness d q σ r)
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
    ∃ q σ r, Witness d q σ r ∧ (graph.Script o Q ∨
      ∀ L, 5 ≤ L → size (Schema.collect q) ≤ L → ∀ k, size (Schema.collect q) < k →
        Paid o Q F q σ L k) := by
  obtain ⟨q,τ,r,t⟩ := locate d
  refine ⟨q,τ,r,t,or_iff_not_imp_left.mpr ?_⟩
  intro no L len u k b
  obtain ⟨ρ,i,_,z,pay⟩ := core_of_no_script o no len (k+1)
  obtain ⟨v,_,_,c,p,n,a,m⟩ := t.paid z pay u b
  exact ⟨ρ,i,v,c,p,ready v τ,n,a,m⟩

theorem contrast (o : OrderD) : ∃ ρ v, Lose o ρ v ∧ Pay v (bank 10 11) ∧
    No B o ρ v (tr allZero true (Schema.collect withOmega)) ∧
    Trace B o ρ 10 11 v (tr allZero true (Schema.collect withOmega)) ∧
    ∀ τ, Ready v τ → ¬No B o ρ v (tr τ true R5KFairInduction.source) := by
  obtain ⟨ρ,_,_,_,_,_,loss,pay,_⟩ := fork o 10 11
  obtain ⟨v,_,j,n,a⟩ := paid_gap double_fails double_mat double_fresh loss pay le_rfl (by decide)
  exact ⟨ρ,v,j.lose,j.paid,n,a,fun _ u => family.induction_closed _
    (HeadBackground.weaken R5KFairInduction.mat) R5KFairInduction.fresh u j.lose j.paid
    (by decide) (by decide)⟩

#print axioms analyse
#print axioms contrast
#print axioms concrete
#print axioms Columns.induction_closed
#print axioms compiled
#print axioms twin_obstacle
#print axioms fork
#print axioms R5KFairInduction.paid
#print axioms R5KFairInduction.walk
#print axioms R5KFairInduction.rank_covered

end R5KFairRegular
