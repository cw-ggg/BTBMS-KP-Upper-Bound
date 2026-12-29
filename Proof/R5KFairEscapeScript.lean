import R5KFairEscapeStable

/-! A finite choice of bodies after the common world is fixed suffices. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEscape
open R5KFairSimultaneous R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function R5KWorlds
open R5KLowerRestart.FairRun (graph order)
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u : World} {i L U m n : ℕ} {s : Site} {d : Tree F false true [goal Q]} {β : Type*}

def Common (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i m L : ℕ) (w : World) :=
  Pay w (bank L (fuel L m)) ∧ ∀ C, Core C o ρ Q i L w

theorem saturated_or_script (o : OrderD) (d : Tree F false true [goal Q])
    (ht : d.height+1 < m) (cuts : d.cuts < m) (bud : width Q m ≤ n)
    (T : Finset β) (P : β → Query) (stable : ∀ t ∈ T, Stable (P t)) :
    graph.Script o Q ∨ ∃ ρ i L w, n ≤ L ∧ L ≤ n + T.card * charge m ∧
      Common o ρ Q i m L w ∧ Joint o ρ Q d i L m w ∧ Saturated o ρ Q d i L m w T P := by
  let U := n + T.card * charge m
  have len : 5 ≤ U := by unfold width at bud; unfold U; omega
  by_cases h : ∃ ρ i w, Common o ρ Q i m U w
  · obtain ⟨ρ,i,w,a⟩ := h
    have carry : ∀ {R L w v g}, Common o ρ Q i m R w → reserve L m ≤ bank R (R+1) → n ≤ L →
        Lose o ρ v → Pay v (bank R (R+1)) → Keep w v (reserve L m) g → Common o ρ Q i m L v := by
      intro R L w v g start r l loss pay k
      have h := pay.lower (show bank L (fuel L m) ≤ _ from le_trans (by unfold reserve bank; omega) r)
      refine ⟨h,fun C => ?_⟩
      have c := start.2 C
      have z : Core C o ρ Q i L w := ⟨c.lose,by unfold width at bud; omega,c.num,c.bad⟩
      exact z.move (k := 0) ⟨reduceKeep k (by unfold reserve bank fuel; omega),loss,
        h.lower (by unfold bank; omega)⟩
    obtain ⟨L,b,h,u,j,t⟩ := saturateFrom (i := i) (Common o ρ Q i m) a carry ht cuts bud T P stable le_rfl
    exact .inr ⟨ρ,i,L,u,b,h,j,joint (fun B => rooted d ht cuts (bud.trans b) (j.2 B) j.1),t⟩
  refine .inl ⟨World,game body o U,rules body o len,_,fuel U m,?_,start body o U _⟩
  intro ρ i w l p a t
  exact h ⟨ρ,i,w,p,fun B => switch B (B := body) ⟨l,len,a,t⟩⟩

def byBody (B : Body) : Query := fun C _ _ => C = B

theorem byBody_stable (B : Body) : Stable (byBody B) := fun _ _ _ _ _ _ _ _ _ h => h

/-- The body may depend on the common endpoint. No control of exits at
other worlds is needed beyond the guard. -/
def Select (o : OrderD) (Q : Declared.Order) (d : Tree F false true [goal Q]) :=
  ∃ (m n : ℕ) (D : Finset Body), d.height+1 < m ∧ d.cuts < m ∧ width Q m ≤ n ∧
    ∀ ρ i L w, n ≤ L → L ≤ n + D.card * charge m → Common o ρ Q i m L w →
      Joint o ρ Q d i L m w → ∃ B ∈ D, Clean B o ρ Q d i L m w ∧
        ∀ s τ, ¬OnSite B o ρ Q d i L w s τ

theorem script (h : Select o Q d) : graph.Script o Q := by
  obtain ⟨m,n,D,ht,cuts,bud,h⟩ := h
  rcases saturated_or_script o d ht cuts bud D byBody (fun B _ => byBody_stable B) with
    a|⟨ρ,i,L,w,l,r,j,k,e⟩
  · exact a
  obtain ⟨B,b,c,f⟩ := h ρ i L w l r j k
  obtain ⟨s,mem,u,τ,data,obs,path⟩ := hit_of_challenge c (k.1 B)
  obtain ⟨C,t,σ,eq,run⟩ := e B b ⟨B,s,u,τ,rfl,mem,data,obs,path⟩
  change C = B at eq
  exact (f t σ (eq ▸ run)).elim

def OnMinimal (o : OrderD) := ∀ (Q : Declared.Order) (F : Set Formula), Essential Q F →
  ∃ d : Tree F false true [goal Q], Select o Q d

theorem compile (ok : OnMinimal o) : R5KUpper.Compile (graph.Script o) := by
  apply Record.compile
  intro Q F d m fin sub _ _ _
  obtain ⟨G,_,ess⟩ := minimize_source fin sub (show Prov F false true [goal Q] from ⟨d⟩)
  obtain ⟨_,h⟩ := ok Q G ess
  exact script h

end R5KFairEscape
