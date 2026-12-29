import R5KFairSelectFour

/-! Dynamic choice from an unrestricted range, with a finite decrease budget. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
open R5KWorlds
open R5KLowerRestart.FairRun (graph)
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u v : World} {i L q m n : ℕ} {f g : X → X} {d : Tree F false true [goal Q]}
  {T : Finset (Task F Q)}

/-- After seeing the valuation, number and paid world, choose a score bound.
At each later placement the proof and body may be chosen afresh. At a
nondecreasing reply a further placement must exhibit a local escape. -/
def Adaptive (o : OrderD) (Q : Declared.Order) (F : Set Formula) :=
  ∃ m L q, width Q m ≤ L ∧ bank L (fuel L m) ≤ q ∧
    ∀ ρ i w, Core emptyB o ρ Q i L w → Pay w (q+1) →
      ∃ (n : ℕ) (score : World → ℕ), ∀ v f, Pass o ρ w v q f → score v ≤ n ∧
        ∃ t : Task F Q, Fits m t ∧ ∀ u g, Pass o ρ v u q g → score v ≤ score u →
          ∃ y j, Pass o ρ u y q j ∧ Open t o ρ i L m y

theorem adaptive_bound (a : Adaptive o Q F) : Ceiling o Q := by
  obtain ⟨m,L,q,b,room,a⟩ := a
  refine ⟨q+1,?_⟩
  intro ρ i w l p c t
  have z : Core emptyB o ρ Q i L w := ⟨l,by unfold width at b; omega,c,t⟩
  have fee : Pay w (q+1) := Pay.lower (show Pay w (bank 5 (q+1)) from p) (by unfold bank; omega)
  obtain ⟨n,score,ans⟩ := a ρ i w z fee
  have low : bank L 1 ≤ q := by unfold bank fuel at *; omega
  suffices run : ∀ r v f, Pass o ρ w v q f → score v ≤ r → Funds v q ((r+1)*m) → False by
    obtain ⟨v,f,j,h⟩ := stock l fee ((n+1)*m)
    exact run n v f j (ans v f j).1 h
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro v f j le cash
    obtain ⟨_,x,fit,k⟩ := ans v f j
    rw [Nat.succ_mul] at cash
    obtain ⟨u,g,h,pay,force⟩ := root x.1 fit.1 fit.2 b room
      (switch x.2 (z.move (asStep j low))) cash
    rcases lt_or_ge (score u) (score v) with drop|rise
    · have smaller := drop.trans_le le
      exact ih _ smaller u _ (join j h) le_rfl (pay.lower (Nat.mul_le_mul_right m smaller))
    obtain ⟨y,d,next,ok,no⟩ := k u g h rise
    have core := z.move (asStep (join (join j h) next) low)
    obtain ⟨s,τ,hit⟩ := (force y d next).hit (switch _ core) (next.paid.lower room) b ok
    exact no s τ hit

/-- The old finite-menu criterion admits a concrete decreasing score:
count tasks that can still escape at some placement. -/
theorem adapt (a : Respond o Q F) : Adaptive o Q F := by
  obtain ⟨m,L,q,b,room,a⟩ := a
  refine ⟨m,L,q,b,room,fun ρ i w z fee => ?_⟩
  obtain ⟨T,fit,k⟩ := a ρ i w z fee
  let live := fun v => T.filter (fun t => ∃ u g, Pass o ρ v u q g ∧ Open t o ρ i L m u)
  refine ⟨T.card,fun v => (live v).card,fun v f j => ?_⟩
  have bound : (live v).card ≤ T.card := Finset.card_le_card (Finset.filter_subset ..)
  obtain ⟨v',g,p,t,h,e⟩ := k v f j
  refine ⟨bound,t,fit _ h,fun u r s le => ?_⟩
  have sub : live u ⊆ live v := by
    intro x a
    obtain ⟨b,y,g,c,h⟩ := Finset.mem_filter.mp a
    exact Finset.mem_filter.mpr ⟨b,y,_,join s c,h⟩
  have mem : t ∈ live v := Finset.mem_filter.mpr ⟨h,v',g,p,e⟩
  rw [← Finset.eq_of_subset_of_card_le sub le] at mem
  exact (Finset.mem_filter.mp mem).2

theorem adaptive_compile (h : ∀ (Q : Declared.Order) (F : Set Formula), Essential Q F → Adaptive o Q F) :
    R5KUpper.Compile (graph.Script o) :=
  R5KFairEscape.compile ((minimal_iff o).mpr fun Q F e => adaptive_bound (h Q F e))
end R5KFairSelect
