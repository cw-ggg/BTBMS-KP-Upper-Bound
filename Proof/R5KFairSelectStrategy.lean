import R5KFairSelectMenu

/-! A selector can use the first world and respond to a later placement. -/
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

def Open (t : Task F Q) (o : OrderD) (ρ : Valuation) (i L m : ℕ) (w : World) :=
  LocalGuard t.2 o ρ Q t.1 i L m w ∧ ∀ s τ, ¬OnSite t.2 o ρ Q t.1 i L w s τ

/-- A finite menu chosen after the paid core, then one responding continuation
for each placement. Both the proof and the body can change inside the menu. -/
def Respond (o : OrderD) (Q : Declared.Order) (F : Set Formula) :=
  ∃ m L q, width Q m ≤ L ∧ bank L (fuel L m) ≤ q ∧
    ∀ ρ i w, Core emptyB o ρ Q i L w → Pay w (q+1) →
      ∃ T : Finset (Task F Q), (∀ t ∈ T, Fits m t) ∧ ∀ v f, Pass o ρ w v q f →
        ∃ u g, Pass o ρ v u q g ∧ ∃ t ∈ T, Open t o ρ i L m u

/-- A numerical bound on this specific original arena. -/
def Ceiling (o : OrderD) (Q : Declared.Order) :=
  ∃ k, (game emptyB o 5).ClosedAt (Inc o) Q k

theorem bound (h : Respond o Q F) : Ceiling o Q := by
  obtain ⟨m,L,q,b,r,h⟩ := h
  refine ⟨q+1,?_⟩
  intro ρ i w l p a t
  have z : Core emptyB o ρ Q i L w := ⟨l,by unfold width at b; omega,a,t⟩
  have fee : Pay w (q+1) := Pay.lower (show Pay w (bank 5 (q+1)) from p) (by unfold bank; omega)
  obtain ⟨T,fit,k⟩ := h ρ i w z fee
  obtain ⟨v,f,j,e⟩ := block fit b r z fee
  obtain ⟨u,g,s,x,mx,ok,no⟩ := k v f j
  obtain ⟨site,τ,y⟩ := (e u g s).hit x mx ok
  exact no site τ y

theorem respond (h : Select o Q d) : Respond o Q F := by
  obtain ⟨m,L,D,ht,cut,bud,k⟩ := h
  refine ⟨m,L,_,bud,le_rfl,fun ρ i w z _ => ⟨D.image (fun B => (d,B)),?_,?_⟩⟩
  · intro t j
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j
    exact ⟨ht,cut⟩
  intro v f r
  have z' := z.move (asStep r (k := 0) (by unfold bank fuel; omega))
  have j := joint (fun B => rooted d ht cut bud (switch B z') r.paid)
  obtain ⟨B,mem,a,t⟩ := k ρ i L v le_rfl (by omega) ⟨r.paid,fun B => switch B z'⟩ j
  exact ⟨_,_,same r.lose r.paid,(d,B),Finset.mem_image_of_mem (f := fun B => (d,B)) mem,
    a v,t⟩

theorem Ceiling.select (h : Ceiling o Q) (d : Tree F false true [goal Q]) : Select o Q d := by
  obtain ⟨k,c⟩ := h
  let m := d.budget
  let n := max (width Q m) k
  refine ⟨m,n,{emptyB},d.bounds.2.1,d.bounds.2.2,le_max_left ..,?_⟩
  intro ρ i L w l _ common _
  have a := common.2 emptyB
  have b : 5 ≤ L := a.len
  have g : k ≤ L := (le_max_right ..).trans l
  exact (c ρ i w a.lose (common.1.lower (show bank 5 k ≤ bank L (fuel L m) by
    unfold bank fuel; omega)) a.num a.bad).elim

theorem Ceiling.script (h : Ceiling o Q) : graph.Script o Q := by
  obtain ⟨k,c⟩ := h
  exact ⟨World,game emptyB o 5,rules emptyB o le_rfl,_,k,c,start emptyB o 5 _⟩

theorem select_iff (d : Tree F false true [goal Q]) : Select o Q d ↔ Ceiling o Q :=
  ⟨fun h => bound (respond h),fun h => h.select d⟩

theorem minimal_iff (o : OrderD) : OnMinimal o ↔
    ∀ (Q : Declared.Order) (F : Set Formula), Essential Q F → Ceiling o Q := by
  constructor
  · intro h Q F e
    obtain ⟨d,k⟩ := h Q F e
    exact (select_iff d).mp k
  intro h Q F e
  obtain ⟨d⟩ := e.proof
  exact ⟨d,(h Q F e).select d⟩

theorem strategic (h : ∀ (Q : Declared.Order) (F : Set Formula), Essential Q F → Respond o Q F) :
    R5KUpper.Compile (graph.Script o) :=
  R5KFairEscape.compile ((minimal_iff o).mpr fun Q F e => bound (h Q F e))

/-- Separately, the numerical obstruction has no reference to a chosen source. -/
theorem outside (h : ¬ Ceiling o Q) (fit : ∀ t ∈ T, Fits m t) (budget : width Q m ≤ L)
    (room : bank L (fuel L m) ≤ q) :
    ∃ ρ i v, Pay v q ∧ Lose o ρ v ∧ ∀ u g, Pass o ρ v u q g → Blocked o ρ Q T i L m u := by
  have a : ∃ ρ i w, Core emptyB o ρ Q i L w ∧ Pay w (q+1) := by
    by_contra no
    apply h
    refine ⟨q+1,?_⟩
    intro ρ i w l p c t
    exact no ⟨ρ,i,w,⟨l,by unfold width at budget; omega,c,t⟩,
      Pay.lower (show Pay w (bank 5 (q+1)) from p) (by unfold bank; omega)⟩
  obtain ⟨ρ,i,w,z,p⟩ := a
  obtain ⟨v,_,j,r⟩ := block fit budget room z p
  exact ⟨ρ,i,v,j.paid,j.lose,r⟩
end R5KFairSelect
